# Finite generation in exponent three

Lean proves that every finitely generated group of exponent three is finite. This covers the exponent-three case of N. D. Gupta's Kourovka Notebook question, where the group is assumed finitely presented. The other odd prime exponents remain open in the topic. [Frozen target](https://github.com/lean4human/L4H-20261217-164549-40A9-PrimeExponentFinitePresentation/blob/d5503971aac331ed700a88a1820fbec16c63bc0d/lean/targets/proposition/Target.lean) · [Prior reductions](https://github.com/lean4human/L4H-20261217-164549-40A9-PrimeExponentFinitePresentation/issues/2)

The proof uses the two identities $(xy)^3=1$ and $(xy^{-1})^3=1$ to show that each element commutes with each of its conjugates. Consequently, the normal closure of any one element is abelian. The cube identity argument also appears in the discussion of Mazurov's free-action question. [Related proof step](https://github.com/lean4human/L4H-20261217-171812-3723-FreeActionPrimeExponentCyclic/issues/2#issuecomment-7817730071)

Induct on the number of generators. Killing one generator gives a finite quotient by induction. The abelian normal closure of that generator centralizes it, so conjugates of the generator depend only on the coset of the conjugating element. There are finitely many conjugates. They generate an abelian group of exponent dividing three, which is finite. The finite quotient and finite kernel give finiteness of the original group.

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 checked the proof with --trust=0. The concluding theorem uses propext, Classical.choice and Quot.sound. [Lean source](ExponentThree.lean)
