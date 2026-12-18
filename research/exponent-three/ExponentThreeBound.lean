import ExponentThree
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

universe u

private theorem card_bound_of_spanning_family {G : Type*} [CommGroup G] [Finite G]
    {I : Type*} [Finite I] (gen : I → G) (covers : Subgroup.closure (Set.range gen) = ⊤)
    (cube : ∀ g : G, g^3 = 1) : Nat.card G ≤ 3 ^ Nat.card I := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let Gₐ := Additive G
  let : Module (ZMod 3) Gₐ := AddCommGroup.zmodModule cube
  let g : I → Gₐ := fun i => Additive.ofMul (gen i)
  let S := Submodule.span (ZMod 3) (Set.range g)
  have top : S = ⊤ := by
    have closed : Subgroup.closure (Set.range gen) ≤ S.toAddSubgroup.toSubgroup' := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      change Additive.ofMul (gen i) ∈ S
      exact Submodule.subset_span (s := Set.range g) ⟨i,rfl⟩
    rw [covers] at closed
    exact top_unique (fun a _ => closed (show a.toMul ∈ (⊤ : Subgroup G) from trivial))
  have dimension : Module.finrank (ZMod 3) Gₐ ≤ Nat.card I := by
    have bound := finrank_span_le_ncard (R := ZMod 3) (Set.range g) (Set.finite_range g)
    rw [show Submodule.span (ZMod 3) (Set.range g) = ⊤ from top, finrank_top] at bound
    rw [Set.ncard_def] at bound
    exact bound.trans (Nat.card_le_card_of_surjective
      (fun i : I => (⟨g i, ⟨i,rfl⟩⟩ : Set.range g)) (by rintro ⟨a,i,rfl⟩; exact ⟨i,rfl⟩))
  have : Module.Finite (ZMod 3) Gₐ := Module.Finite.of_finite
  change Nat.card Gₐ ≤ 3 ^ Nat.card I
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide) dimension

theorem exponent_three_kernel_card_bound {G : Type u} [Group G]
    (cube : ∀ g : G, g ^ 3 = 1) (x : G)
    [Finite (G ⧸ Subgroup.normalClosure ({x} : Set G))] :
    Nat.card (Subgroup.normalClosure ({x} : Set G)) ≤
      3 ^ Nat.card (G ⧸ Subgroup.normalClosure ({x} : Set G)) := by
  let N := Subgroup.normalClosure ({x} : Set G)
  have : Finite N := cube_normal_closure_finite cube x
  have : IsMulCommutative N := cube_normal_closure_commutative cube x
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := fun _ _ => mul_comm' _ _ }
  have xIn : x ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton x)
  let rep (q : G ⧸ N) : G := Quotient.out q
  let gen (q : G ⧸ N) : N := ⟨rep q * x * (rep q)⁻¹, Subgroup.Normal.conj_mem inferInstance _ xIn _⟩
  have covers : Subgroup.closure (Set.range gen) = ⊤ := by
    let H := Subgroup.closure (Set.range gen)
    have mapped : H.map N.subtype = N := by
      refine le_antisymm (Subgroup.map_subtype_le _) ?_
      change Subgroup.closure (Group.conjugatesOfSet ({x} : Set G)) ≤ H.map N.subtype
      rw [Subgroup.closure_le]
      intro z conjugate
      obtain ⟨y, hy, hc⟩ := Group.mem_conjugatesOfSet_iff.mp conjugate
      have equal : y = x := hy
      subst y
      obtain ⟨g, rfl⟩ := isConj_iff.mp hc
      let q := QuotientGroup.mk' N g
      have quotientEqual : QuotientGroup.mk' N (rep q) = QuotientGroup.mk' N g := Quotient.out_eq q
      obtain ⟨a, ha, equal⟩ := (QuotientGroup.mk'_eq_mk' N).mp quotientEqual
      have commute : a*x = x*a := by
        exact congrArg Subtype.val (mul_comm (⟨a,ha⟩ : N) (⟨x,xIn⟩ : N))
      refine ⟨gen q, Subgroup.subset_closure ⟨q,rfl⟩, ?_⟩
      change rep q * x * (rep q)⁻¹ = g * x * g⁻¹
      rw [← equal, mul_inv_rev]
      calc
        rep q * x * (rep q)⁻¹ = rep q * (x*a) * a⁻¹ * (rep q)⁻¹ := by group
        _ = _ := by rw [← commute]; group
    apply top_unique
    intro n _
    obtain ⟨y, hy, equal⟩ := (show (n : G) ∈ H.map N.subtype by rw [mapped]; exact n.property)
    exact (Subtype.ext equal : y = n) ▸ hy
  exact card_bound_of_spanning_family gen covers (fun g => Subtype.ext (cube g))

#print axioms exponent_three_kernel_card_bound

def cubeGroupOrderBound : ℕ → ℕ
  | 0 => 1
  | n+1 => cubeGroupOrderBound n * 3 ^ cubeGroupOrderBound n

theorem order_le_cubeGroupOrderBound (n : ℕ) :
    ∀ (G : Type u) [Group G] (s : Finset G), s.card ≤ n →
      Subgroup.closure (s : Set G) = ⊤ → (∀ x : G, x^3 = 1) →
        Nat.card G ≤ cubeGroupOrderBound n := by
  classical
  induction n with
  | zero =>
    intro G _ s hs generates _
    have empty : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    have botTop : (⊥ : Subgroup G) = ⊤ := by simpa [empty] using generates
    have : Subsingleton G := ⟨fun x y =>
      (Subgroup.mem_bot.mp (botTop.symm ▸ Subgroup.mem_top x)).trans
      (Subgroup.mem_bot.mp (botTop.symm ▸ Subgroup.mem_top y)).symm⟩
    simp [cubeGroupOrderBound]
  | succ n ih =>
    intro G _ s hs generates cube
    by_cases empty : s = ∅
    · have previous := ih G s (by simp [empty]) generates cube
      exact previous.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
    obtain ⟨x, xIn⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let N := Subgroup.normalClosure ({x} : Set G)
    let q := QuotientGroup.mk' N
    let reduced := (s.erase x).image q
    have reducedCard : reduced.card ≤ n := by
      calc
        reduced.card ≤ (s.erase x).card := Finset.card_image_le
        _ ≤ n := by rw [Finset.card_erase_of_mem xIn]; omega
    have reducedGenerates : Subgroup.closure (reduced : Set (G ⧸ N)) = ⊤ := by
      apply top_unique
      have allGenerate : Subgroup.closure (q '' (s : Set G)) = ⊤ := by
        rw [← MonoidHom.map_closure, generates,
          Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N)]
      rw [← allGenerate, Subgroup.closure_le]
      rintro _ ⟨y, hy, rfl⟩
      by_cases same : y = x
      · subst y
        have qx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr
          (Subgroup.subset_normalClosure (Set.mem_singleton _))
        rw [qx]
        exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Finset.mem_image.mpr
          ⟨y, Finset.mem_erase.mpr ⟨same, hy⟩, rfl⟩)
    have reducedCube (g : G ⧸ N) : g ^ 3 = 1 := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N g
      rw [← map_pow, cube, map_one]
    have : Finite (G ⧸ N) := cube_finite_by_generators n _ reduced reducedCard
      reducedGenerates reducedCube
    have quotientBound := ih (G ⧸ N) reduced reducedCard reducedGenerates reducedCube
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    exact Nat.mul_le_mul quotientBound ((exponent_three_kernel_card_bound cube x).trans
      (Nat.pow_le_pow_right (by decide) quotientBound))

example : cubeGroupOrderBound 1 = 3 := by decide
example : cubeGroupOrderBound 2 = 81 := by decide

#print axioms order_le_cubeGroupOrderBound
