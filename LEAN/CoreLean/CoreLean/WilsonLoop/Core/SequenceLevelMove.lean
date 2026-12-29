module

public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# The moves of the layer `n` of the old sequence of a step

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) the
step moves the field of the layer `n` of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` on the bonds `𝖻(𝒪)` of
`T^{(n)}` which meet `𝒪 = Ω_{n+1}`, and leaves it on the other bonds of `T^{(n)}`
(`prop:action-fluctuation`: `V_n = e^{iB'}V^{(n)}` on `𝖻(𝒪)`).  By the separation
`eq:separation` the first end of a bond meeting `Ω_{n+1}` lies in `Ω_n`.  The moves at which
`prop:action-fluctuation` asks the minimality of the moved configuration are here the functions on
the bonds of `T^{(n)}` which vanish at every bond whose first end lies outside `Ω_n`
(`DomainSeq.IsLevelMove`): these are the moves which the constraint field of the old sequence reads
in full, its rows (`Lattices.LBond.IsLevelRow`) being the bonds of the layer `n` with first end in
`Ω_n`.  They contain the Core's moves on `𝖻(𝒪)` (`DomainSeq.isLevelMove_of_forall_notMem`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsLevelMove`: a function on the bonds of `T^{(n)}` vanishing at the
  bonds whose first end lies outside `Ω_n`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.centre_mem_Ω_of_mem_bondsMeeting`: the first end of a bond of
  `T^{(n)}` meeting `Ω_{n+1}` lies in `Ω_n`.
* `CoreLean.WilsonLoop.DomainSeq.isLevelMove_of_forall_notMem`: a function vanishing off the bonds
  `𝖻(𝒪)` meeting `Ω_{n+1}` is a move of the layer `n`.

## References

* Core `def:sequence`, `eq:separation`, `def:step-setting`, `prop:action-fluctuation`,
  `lem:step-field`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

namespace DomainSeq

variable {S : Scales} {e R n : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)

/-- **The first end of a bond of `T^{(n)}` meeting `Ω_{n+1}` lies in `Ω_n`** (Core `def:sequence`,
`eq:separation`): the two ends are `L^n` apart, much less than the separation `R M L^n`.  This is
`lem:layer-bonds`(i), which upstream proves on the level lattice of a `SeqDom`
(`RetainedUnit.box_point_mem_Ω`). -/
theorem centre_mem_Ω_of_mem_bondsMeeting (hn : n < S.k) {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ S.bondsMeeting n hn.le (D.Ω (n + 1))) : (S.cells n hn.le).centre b.2 ∈ D.Ω n := by
  rcases Scales.mem_bondsMeeting.1 hb with h | h
  · exact D.Ω_succ_subset n h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [D.Ω_zero]
    exact Finset.mem_univ _
  by_contra hc
  have hsep := D.sep n hpos hn _ (Finset.mem_compl.2 hc) _ h
  have hd : R * S.L ^ e * S.L ^ n + 1 ≤ S.L ^ n - 1 :=
    hsep.trans (Nat.sub_le_sub_right ((S.cells n hn.le).dinf_centre_add_unit_le b.2 b.1) 1)
  have hR : 1 ≤ R * S.L ^ e := Nat.one_le_iff_ne_zero.2
    (mul_ne_zero (NeZero.ne R) (pow_ne_zero _ S.L_pos.ne'))
  have hL := Nat.le_mul_of_pos_left (S.L ^ n) hR
  omega

omit [NeZero R]

/-- **A move of the layer `n` of the old sequence** (Core `prop:action-fluctuation`,
`def:step-setting`): a function on the bonds of `T^{(n)}` which vanishes at every bond whose first
end lies outside `Ω_n`.  The Core's moves `B'` live on the bonds `𝖻(𝒪)` meeting `Ω_{n+1}`, extended
by `0`; they are moves of the layer `n` (`isLevelMove_of_forall_notMem`).  These are the moves which
the constraint field of the old sequence reads in full: its rows (`Lattices.LBond.IsLevelRow`) are
the bonds of the layer `n` with first end in `Ω_n`.  Not to be confused with
`DomainSeq.IsLayerMove`, a move of a configuration. -/
def IsLevelMove {M : Type*} [Zero M] (n : ℕ) (hn : n ≤ S.k)
    (B : Fin 4 × Site (S.cellNum n) → M) : Prop :=
  ∀ b, (S.cells n hn).centre b.2 ∉ D.Ω n → B b = 0

variable {D} {M M' : Type*} [Zero M] [Zero M'] {hn : n ≤ S.k}
  {B : Fin 4 × Site (S.cellNum n) → M}

theorem IsLevelMove.eq_zero (h : D.IsLevelMove n hn B) {b : Fin 4 × Site (S.cellNum n)}
    (hb : (S.cells n hn).centre b.2 ∉ D.Ω n) : B b = 0 :=
  h b hb

variable (D n hn M) in
theorem isLevelMove_zero : D.IsLevelMove n hn (0 : Fin 4 × Site (S.cellNum n) → M) :=
  fun _ _ ↦ rfl

/-- **A move of the layer `n` stays one under a map fixing `0`**, for instance the inclusion
`𝔤 → 𝔤^c` (`LieSpace.toLieC`). -/
theorem IsLevelMove.map (h : D.IsLevelMove n hn B) {f : M → M'} (hf : f 0 = 0) :
    D.IsLevelMove n hn fun b ↦ f (B b) :=
  fun b hb ↦ (congrArg f (h b hb)).trans hf

/-- **Under an injective map fixing `0`, a function is a move of the layer `n` iff its image
is.** -/
theorem isLevelMove_comp_iff {f : M → M'} (hf : Function.Injective f) (hf0 : f 0 = 0) :
    (D.IsLevelMove n hn fun b ↦ f (B b)) ↔ D.IsLevelMove n hn B :=
  ⟨fun h b hb ↦ hf ((h b hb).trans hf0.symm), fun h ↦ h.map hf0⟩

/-- **A function vanishing off the bonds meeting `Ω_{n+1}` is a move of the layer `n`** (Core
`prop:action-fluctuation`: the moves `B'` on `𝖻(𝒪)`, extended by `0`): the first end of a bond
meeting `Ω_{n+1}` lies in `Ω_n` (`centre_mem_Ω_of_mem_bondsMeeting`). -/
theorem isLevelMove_of_forall_notMem [NeZero R] (hn : n < S.k)
    (h : ∀ b ∉ S.bondsMeeting n hn.le (D.Ω (n + 1)), B b = 0) : D.IsLevelMove n hn.le B :=
  fun b hb ↦ h b fun hm ↦ hb (D.centre_mem_Ω_of_mem_bondsMeeting hn hm)

end DomainSeq

end CoreLean.WilsonLoop
