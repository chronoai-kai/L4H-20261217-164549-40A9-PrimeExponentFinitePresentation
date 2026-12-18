import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Data.Finset.Lattice.Fold

namespace LocalFiniteModels

universe u
variable {G : Type u} [Group G]

def PreservesProducts {H : Type u} [Group H] (S : Finset G) (f : G → H) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S → f (a * b) = f a * f b

def HasFiniteModels (G : Type u) [Group G] : Prop :=
  ∀ S : Finset G, 1 ∈ S →
    ∃ (H : Type u) (_ : Group H) (_ : Finite H) (f : G → H),
      Set.InjOn f (S : Set G) ∧ f 1 = 1 ∧ PreservesProducts S f

private theorem word_has_finite_support {n : ℕ}
    (presentation : FreeGroup (Fin n) →* G) (w : FreeGroup (Fin n)) :
    ∃ S : Finset G, ∀ {H : Type u} [Group H] (f : G → H),
      f 1 = 1 → PreservesProducts S f →
      FreeGroup.lift (fun x => f (presentation (FreeGroup.of x))) w = f (presentation w) := by
  classical
  induction w using FreeGroup.induction_on with
  | one =>
    exact ⟨∅, fun f hf _ => by simp [hf]⟩
  | of x =>
    exact ⟨∅, fun f _ _ => by simp⟩
  | inv_of x _ =>
    let g := presentation (FreeGroup.of x)
    refine ⟨{g, g⁻¹, 1}, fun f hf hmul => ?_⟩
    have product := hmul g (by simp) g⁻¹ (by simp) (by simp)
    have inverse : f g⁻¹ = (f g)⁻¹ := by
      rw [mul_inv_cancel, hf] at product
      exact eq_inv_of_mul_eq_one_right product.symm
    simpa [g] using inverse.symm
  | mul a b ihA ihB =>
    obtain ⟨SA, hA⟩ := ihA
    obtain ⟨SB, hB⟩ := ihB
    let ga := presentation a
    let gb := presentation b
    refine ⟨SA ∪ SB ∪ {ga, gb, ga * gb}, fun f hf hmul => ?_⟩
    have preservesA : PreservesProducts SA f := by
      intro x hx y hy hxy
      exact hmul x (by simp [hx]) y (by simp [hy]) (by simp [hxy])
    have preservesB : PreservesProducts SB f := by
      intro x hx y hy hxy
      exact hmul x (by simp [hx]) y (by simp [hy]) (by simp [hxy])
    rw [map_mul, map_mul, hA f hf preservesA, hB f hf preservesB]
    exact (hmul ga (by simp) gb (by simp) (by simp)).symm

theorem residuallyFinite_of_finitePresentation [Group.IsFinitelyPresented G]
    (models : HasFiniteModels G) : Group.ResiduallyFinite G := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{u}
  intro g hg
  obtain ⟨n, π, onto, relations, finiteRelations, generates⟩ :=
    (inferInstance : Group.IsFinitelyPresented G).out
  obtain ⟨w, hw⟩ := onto g
  choose support hsupport using word_has_finite_support π
  let words := insert w finiteRelations.toFinset
  let S := insert 1 (insert g (words.biUnion support))
  obtain ⟨H, groupH, finiteH, f, hinj, hone, hmul⟩ := models S (by simp [S])
  let ψ : FreeGroup (Fin n) →* H := FreeGroup.lift fun x => f (π (FreeGroup.of x))
  have agrees (v : FreeGroup (Fin n)) (hv : v ∈ words) : ψ v = f (π v) := by
    apply hsupport v f hone
    have included : support v ⊆ S := by
      intro a ha
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨v, hv, ha⟩
    exact fun a ha b hb hab => hmul a (included ha) b (included hb) (included hab)
  have kernel : π.ker ≤ ψ.ker := by
    rw [← generates]
    apply Subgroup.normalClosure_le_normal
    intro r hr
    have relation : π r = 1 := π.mem_ker.mp (generates ▸ Subgroup.subset_normalClosure hr)
    exact ψ.mem_ker.mpr (by rw [agrees r (by simp [words, hr]), relation, hone])
  let quotientMap := QuotientGroup.lift π.ker ψ kernel
  let equiv := QuotientGroup.quotientKerEquivOfSurjective π onto
  let separation : G →* H := quotientMap.comp equiv.symm.toMonoidHom
  have evaluate : separation (π w) = ψ w := by
    suffices eqv : equiv.symm (π w) = (w : FreeGroup (Fin n) ⧸ π.ker) by
      change quotientMap (equiv.symm (π w)) = ψ w
      rw [eqv]
      rfl
    apply equiv.injective
    rw [equiv.apply_symm_apply]
    rfl
  refine ⟨H, groupH, finiteH, separation, ?_⟩
  rw [← hw, evaluate, agrees w (by simp [words]), hw, ← hone]
  exact fun eq => hg (hinj (by simp [S]) (by simp [S]) eq)

theorem finite_of_uniform_quotient_bound [Group.IsFinitelyPresented G]
    (models : HasFiniteModels G) (bound : ℕ)
    (bounded : ∀ N : Subgroup G, N.Normal → N.FiniteIndex → N.index ≤ bound) :
    Finite G := by
  classical
  have rf := residuallyFinite_of_finitePresentation models
  let available (m : ℕ) : Prop := ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ N.index = m
  have topBound : (⊤ : Subgroup G).index ≤ bound :=
    bounded ⊤ inferInstance inferInstance
  have topAvailable : available (⊤ : Subgroup G).index :=
    ⟨⊤, inferInstance, inferInstance, rfl⟩
  obtain ⟨N, normalN, finiteIndexN, greatest⟩ :=
    Nat.findGreatest_spec topBound topAvailable
  have below (M : Subgroup G) (normalM : M.Normal) (finiteIndexM : M.FiniteIndex) :
      N ≤ M := by
    have maxIndex : (N ⊓ M).index ≤ N.index := by
      rw [greatest]
      exact Nat.le_findGreatest (bounded (N ⊓ M) inferInstance inferInstance)
        ⟨N ⊓ M, inferInstance, inferInstance, rfl⟩
    have eqSubgroup : N ⊓ M = N := by
      by_contra unequal
      exact (not_lt_of_ge maxIndex) (Subgroup.index_strictAnti
        (lt_of_le_of_ne inf_le_left unequal))
    exact eqSubgroup ▸ inf_le_right
  have trivial : N = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall N).mpr
    intro g hg
    apply Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mp rf
    intro M
    exact below M.toSubgroup inferInstance inferInstance hg
  exact Nat.finite_of_card_ne_zero (by
    rw [← Subgroup.index_bot, ← trivial]
    exact finiteIndexN.index_ne_zero)

end LocalFiniteModels

#print axioms LocalFiniteModels.residuallyFinite_of_finitePresentation

#print axioms LocalFiniteModels.finite_of_uniform_quotient_bound
