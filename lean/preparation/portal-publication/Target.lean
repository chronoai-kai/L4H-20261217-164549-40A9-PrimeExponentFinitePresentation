import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.GroupTheory.Exponent

def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Group G], Group.IsFinitelyPresented G →
    (Monoid.exponent G).Prime → Finite G