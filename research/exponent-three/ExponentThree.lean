import Mathlib

open scoped Pointwise

universe u

theorem cube_conjugate_commutes {G : Type u} [Group G]
    (cube : ∀ g : G, g ^ 3 = 1) (x y : G) :
    Commute (y * x * y⁻¹) x := by
  have sq (g : G) : g * g = g⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [pow_succ] using cube g
  have sandwich (a b : G) : a * b * a = b⁻¹ * a⁻¹ * b⁻¹ := by
    have he : (a * b * a) * (b * a * b) = 1 := by
      calc
        (a * b * a) * (b * a * b) = (a * b) ^ 3 := by simp [pow_succ, mul_assoc]
        _ = 1 := cube _
    simpa [mul_inv_rev, mul_assoc] using eq_inv_of_mul_eq_one_left he
  calc
    (y * x * y⁻¹) * x = y * (x * y⁻¹ * x) := by group
    _ = y⁻¹ * x⁻¹ * y := by
      rw [sandwich, inv_inv]
      calc
        y * (y * x⁻¹ * y) = (y * y) * x⁻¹ * y := by group
        _ = _ := by rw [sq y]
    _ = (x * y * x) * y⁻¹ := by
      rw [sandwich]
      have h := sq y⁻¹
      rw [inv_inv] at h
      calc
        y⁻¹ * x⁻¹ * y = (y⁻¹ * x⁻¹) * (y⁻¹ * y⁻¹) := by rw [h]
        _ = (y⁻¹ * x⁻¹ * y⁻¹) * y⁻¹ := by group
    _ = x * (y * x * y⁻¹) := by group

theorem cube_normal_closure_commutative {G : Type u} [Group G]
    (cube : ∀ g : G, g ^ 3 = 1) (x : G) :
    IsMulCommutative (Subgroup.normalClosure ({x} : Set G)) := by
  apply Subgroup.isMulCommutative_closure
  intro a ha b hb _
  obtain ⟨a₀, hae, hac⟩ := Group.mem_conjugatesOfSet_iff.mp ha
  obtain ⟨b₀, hbe, hbc⟩ := Group.mem_conjugatesOfSet_iff.mp hb
  have ea : a₀ = x := hae
  have eb : b₀ = x := hbe
  subst a₀
  subst b₀
  obtain ⟨g, rfl⟩ := isConj_iff.mp hac
  obtain ⟨h, rfl⟩ := isConj_iff.mp hbc
  have he := cube_conjugate_commutes cube x (h⁻¹ * g)
  have he' := he.map (MulAut.conj h).toMonoidHom
  convert he' using 1
  · simp [MulAut.conj_apply]
    group
  · simp [MulAut.conj_apply]

theorem cube_normal_closure_finite {G : Type u} [Group G]
    (cube : ∀ g : G, g ^ 3 = 1) (x : G)
    [Finite (G ⧸ Subgroup.normalClosure ({x} : Set G))] :
    Finite (Subgroup.normalClosure ({x} : Set G)) := by
  classical
  let N := Subgroup.normalClosure ({x} : Set G)
  let : IsMulCommutative N := cube_normal_closure_commutative cube x
  let commGroup : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun a b => mul_comm' a b }
  have hx : x ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton x)
  let r (q : G ⧸ N) : G := Quotient.out q
  have hr (q : G ⧸ N) : QuotientGroup.mk' N (r q) = q := Quotient.out_eq q
  have hset : Group.conjugatesOfSet ({x} : Set G) =
      Set.range (fun q : G ⧸ N => r q * x * (r q)⁻¹) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hye, hyc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
      have hy : y = x := hye
      subst y
      obtain ⟨g, rfl⟩ := isConj_iff.mp hyc
      let q := QuotientGroup.mk' N g
      have hq : QuotientGroup.mk' N (r q) = QuotientGroup.mk' N g := hr q
      obtain ⟨a, ha, hag⟩ := (QuotientGroup.mk'_eq_mk' N).mp hq
      refine ⟨q, ?_⟩
      have hc : a * x = x * a := by
        simpa only [Subgroup.coe_mul] using
          congrArg (fun g : N => (g : G)) (mul_comm (⟨a, ha⟩ : N) (⟨x, hx⟩ : N))
      calc
        r q * x * (r q)⁻¹ = (r q * a) * x * (r q * a)⁻¹ := by
          rw [mul_inv_rev]
          calc
            r q * x * (r q)⁻¹ = r q * (x * a) * a⁻¹ * (r q)⁻¹ := by group
            _ = _ := by rw [← hc]; group
        _ = _ := by rw [hag]
    · rintro ⟨q, rfl⟩
      exact Group.mem_conjugatesOfSet_iff.mpr
        ⟨x, Set.mem_singleton _, isConj_iff.mpr ⟨r q, rfl⟩⟩
  let : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr <|
    (Subgroup.fg_iff N).mpr
      ⟨_, rfl, hset ▸ Set.finite_range _⟩
  change Finite N
  apply CommGroup.finite_of_fg_isMulTorsion
  intro a
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, ?_⟩
  apply Subtype.ext
  change ((a ^ (3 : ℕ) : N) : G) = (1 : G)
  simpa only [Subgroup.coe_pow] using cube (a : G)

theorem cube_finite_by_generators (n : ℕ) :
    ∀ (G : Type u) [Group G] (s : Finset G), s.card ≤ n →
      Subgroup.closure (s : Set G) = ⊤ → (∀ g : G, g ^ 3 = 1) → Finite G := by
  classical
  induction n with
  | zero =>
    intro G _ s hs hgen _
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hs)
    have ht : (⊥ : Subgroup G) = ⊤ := by simpa [he] using hgen
    refine Finite.of_injective (fun _ : G => ()) (fun a b _ => ?_)
    have hone (g : G) : g = 1 :=
      Subgroup.mem_bot.mp (ht.symm ▸ (Subgroup.mem_top g))
    rw [hone a, hone b]
  | succ n ih =>
    intro G _ s hs hgen cube
    by_cases hsmall : s.card ≤ n
    · exact ih G s hsmall hgen cube
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let N := Subgroup.normalClosure ({x} : Set G)
    let q := QuotientGroup.mk' N
    let s' := (s.erase x).image q
    have hcard : s'.card ≤ n := by
      calc
        s'.card ≤ (s.erase x).card := Finset.card_image_le
        _ ≤ n := by rw [Finset.card_erase_of_mem hx]; omega
    have hgen' : Subgroup.closure (s' : Set (G ⧸ N)) = ⊤ := by
      apply top_unique
      have htop : Subgroup.closure (q '' (s : Set G)) = ⊤ := by
        rw [← MonoidHom.map_closure, hgen,
          Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N)]
      rw [← htop, Subgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      by_cases he : z = x
      · subst z
        have hxN : x ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
        have hq : q x = 1 := by
          rw [← map_one q]
          exact (QuotientGroup.mk'_eq_mk' N).mpr ⟨x⁻¹, N.inv_mem hxN, mul_inv_cancel x⟩
        rw [hq]
        exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Finset.mem_image.mpr
          ⟨z, Finset.mem_erase.mpr ⟨he, hz⟩, rfl⟩)
    have hcube' (g : G ⧸ N) : g ^ 3 = 1 := by
      obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective N g
      rw [← map_pow, cube, map_one]
    let : Finite (G ⧸ N) := ih (G ⧸ N) s' hcard hgen' hcube'
    let : Finite N := cube_normal_closure_finite cube x
    let : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact (Subgroup.finite_iff_finite_and_finiteIndex N).mpr ⟨inferInstance, inferInstance⟩

theorem exponent_three_fg_finite {G : Type u} [Group G] [Group.FG G]
    (h : Monoid.exponent G = 3) : Finite G := by
  obtain ⟨n, s, hn, hgen⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  exact cube_finite_by_generators n G s hn.le hgen (h ▸ Monoid.pow_exponent_eq_one)

#print axioms exponent_three_fg_finite
