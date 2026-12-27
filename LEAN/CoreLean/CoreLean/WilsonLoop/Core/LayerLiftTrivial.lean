module

public import CoreLean.WilsonLoop.Core.LayerLift

/-!
# The lift of a datum on a bond at the trivial configuration

At `U = 1` the lifts of Core `def:chain-fields` (`Core/LayerLift.lean`) are the spreads of
`Core/FaceSpread.lean`: the lift by one level is the spread step, the composite lift is the
composite spread, and the lift `I_c` of a datum on a bond `c` of the layers is
`SequenceAverages.layerLift`.  So the averages of `I_c Z` at `U = 1` are those of
`Core/SequenceBondAverageOnto.lean`.

With this we show that the sentence "The composition `I_c` thus satisfies `Q_c I_c Z = 1_c Z`" of
Core `def:chain-fields` needs a condition on `c`.  Let `Ω_{j+1}` be neither empty nor the whole
torus.  Then there is a bond `c'` of `T^{(j+1)}` with one end in `Ω_{j+1}` and one outside.  By the
separation `eq:separation` it has no end in `Ω_{j+2}`, so that it is a bond of the layer `j + 1`,
and the centre of the block of its outer end lies in `Ω_j`.  The bond `c` of `T^{(j)}` from this
centre in the direction of `c'` is then a bond of the layer `j` in the blocks of `c'`, and the
average of `I_c Z` at `c'` is not `0`.  The outer part of the cut sequence (Core
`def:chain-sequences`) is such a sequence: its first domain does not meet `𝒲₂`.

## Main statements

* `CoreLean.MultiscaleAverages.stepLift_one`, `CoreLean.MultiscaleAverages.compLift_one`,
  `CoreLean.SequenceOperators.bondLift_one`: at `U = 1` the lifts are the spreads.
* `CoreLean.SequenceOperators.exists_inBlocks_of_nonempty_compl`: at the boundary of a domain
  there are bonds `c`, `c'` of two successive layers with `c` in the blocks of `c'`, in one
  direction.
* `CoreLean.SequenceOperators.Qseq_one_bondLift_ne_zero`: for such bonds the average of `I_c Z` at
  `c'` is not `0`.
* `CoreLean.SequenceOperators.exists_Qseq_one_bondLift_ne_zero`: **`Q I_c Z = 1_c Z` fails for some
  bond `c` in every sequence with a domain which is neither empty nor the whole torus.**

## References

* Core `def:sequence`, `eq:separation`, `eq:layers`, `def:chain-sequences`, `def:chain-fields`,
  `lem:cut-source`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Lattices SeqDom SequenceIndex LatticePaths BlockPaths AxialReference RetainedGauge
  RelativeAverage RegularAverages BlockHolonomies LatticeKappa StraightExtension BoxGeometry
  AxialStraightLattice
open scoped Matrix.Norms.L2Operator

/-! ### The boundary of a set of sites -/

/-- **A set of sites which is neither empty nor everything has a boundary bond**: a bond with one
end in the set and one outside. -/
theorem exists_boundary_bond {n : ℕ} [NeZero n] {A : Set (Site n)} (hA : A.Nonempty)
    (hA' : Aᶜ.Nonempty) : ∃ y μ,
      (y ∈ A ∧ y + unit n μ ∉ A) ∨ (y + unit n μ ∈ A ∧ y ∉ A) := by
  by_contra! H
  have h1 (y : Site n) (μ : Fin 4) : y ∈ A ↔ y + unit n μ ∈ A := ⟨(H y μ).1, (H y μ).2⟩
  have h2 (μ : Fin 4) (i : ℕ) (y : Site n) : y ∈ A ↔ y + i • unit n μ ∈ A := by
    induction i with
    | zero => simp
    | succ i ih => rw [ih, h1 _ μ, add_assoc, ← succ_nsmul]
  have h3 (s : Finset (Fin 4)) (z y : Site n) :
      y ∈ A ↔ y + ∑ μ ∈ s, (z μ).val • unit n μ ∈ A := by
    induction s using Finset.cons_induction generalizing y with
    | empty => simp
    | cons μ s _ ih => rw [Finset.sum_cons, ← add_assoc, ← ih, ← h2]
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hA, hA'
  refine hb ?_
  have := (h3 Finset.univ (b - a) a).1 ha
  rwa [show ∑ μ, ((b - a) μ).val • unit n μ = b - a from ?_, add_sub_cancel] at this
  funext σ
  simp [Finset.sum_apply, unit, Pi.single_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val]

/-! ### The lifts at the trivial configuration -/

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **At the trivial configuration the lift by one level is the spread step**, face by face
(`spreadStep_single`): the inverse in `𝓛 = 𝓛⁰(Q^{pl}𝓛⁰)⁻¹` is `1` (`faceMean_oneC`). -/
theorem stepLift_one (hj : j < k) :
    stepLift (N := N) h m k j 1 = spreadStep h m k j := by
  refine LinearMap.ext fun C ↦ ?_
  rw [stepLift_apply]
  have hC : C = ∑ κ, ∑ y, Form1.single (κ, y) (C κ y) := by
    funext ν z
    simp only [Finset.sum_apply, Form1.single_apply, Prod.mk.injEq, ite_and]
    simp
  conv_rhs => rw [hC]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [spreadStep_single hj]
  change faceLift₀ oneC _ κ h (Ring.inverse (faceMean oneC _ κ h) _) = _
  rw [faceMean_oneC (four_mul_add_two_le_nn h m k j hj), Ring.inverse_one, one_apply_eq_self]

/-- **At the trivial configuration the composite lift is the composite spread.** -/
theorem compLift_one : ∀ {j : ℕ}, j ≤ k → compLift (N := N) h m k 1 j = spreadComp h m k j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [compLift_succ, spreadComp_succ, compLift_one (by omega),
      Mpow_one (by rw [Units.val_one, LogM_one]), stepLift_one hj]

/-- **`Q_j(1)` inverts the composite lift at the trivial configuration**, on all forms: the case
`U = 1` of `Qcomp_compLift`, which is `Qcomp_one_spreadComp`. -/
theorem Qcomp_one_compLift (hj : j ≤ k) (C : Form1 N (nn h m k j)) :
    Qcomp h m k (fun _ ↦ True) logM 1 j (compLift h m k 1 j C) = C := by
  rw [compLift_one hj]
  exact Qcomp_one_spreadComp (by rw [Units.val_one, LogM_one]) j hj C

/-- **The average at the trivial configuration does not vanish on a datum at one bond in the blocks
of a bond of the next level** in the same direction: some of the straight paths of the mean
transport pass through the bond, and each of them gives the same positive multiple of the datum. -/
theorem Qstep_one_ne_zero {h m k j : ℕ} {μ : Fin 4} {y : Site (nn h m k (j + 1))}
    {w : Site (nn h m k j)} (hn : 4 * h + 4 ≤ nn h m k j) (hw : BoxBond (up h m k j y) h μ μ w)
    {A : Form1 N (nn h m k j)} {Z : Mat} (hZ : Z ≠ 0) (hA : ∀ z, A μ z = if z = w then Z else 0) :
    Qstep h m k j 1 A μ y ≠ 0 := fun h0 ↦ by
  have hsum := sq_smul_Qstep_one_apply A μ y
  rw [Pi.smul_apply, Pi.smul_apply, h0, smul_zero, eq_comm, smul_eq_zero_iff_right
    (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)))), ← Finset.sum_product'] at hsum
  simp only [hA] at hsum
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero,
    or_iff_left hZ, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hsum
  obtain ⟨hv, hv'⟩ := box_bond hn hw
  set v := rep (up h m k j y) h w with hvdef
  -- the straight path through `w` starts at the point `x` of the block
  obtain ⟨x, hx⟩ := offP_surj h (v := Function.update v μ (min (v μ) h)) fun σ ↦ by
    have h1 := hv σ
    by_cases hσ : σ = μ
    · subst hσ
      simp only [Function.update_self]
      simp only [loD, hiD] at h1
      omega
    · simpa [Function.update_of_ne hσ, loD, hiD, hσ] using h1
  refine hsum (x := (x, (v μ - min (v μ) h).toNat)) (Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_range.2 ?_⟩) ?_
  · have := (hv' μ).2
    simp only [hiD, Pi.add_apply, Pi.single_eq_same, or_self, ite_true] at this
    omega
  · rw [← natCast_zsmul, ← ofs_add_single, hx, Int.toNat_of_nonneg (by omega)]
    refine (congrArg (ofs _) (funext fun σ ↦ ?_)).trans (ofs_rep (up h m k j y) h w)
    by_cases hσ : σ = μ
    · subst hσ
      simp [hvdef]
    · simp [Function.update_of_ne hσ, Pi.single_eq_of_ne hσ, hvdef]

end MultiscaleAverages

namespace RetainedGauge

open MultiscaleAverages SequenceAverages RetainedInteriorStraddling RetainedInteriorParentChain

variable {S : SeqDom}

/-- A point of `T^{(j)}` in the blocks of a bond of `T^{(j+1)}` lies in the box of the bond. -/
theorem bm_or_bp_of_mem_blocks {j : ℕ} (hj : j < S.k) {y : Site (nn (hS S) S.mT S.k (j + 1))}
    {μ : Fin 4} {z : Site (nn (hS S) S.mT S.k j)}
    (hz : levelPoint S j z ∈ S.blocks (j + 1) (levelPoint S (j + 1) y) μ) :
    Bm (up (hS S) S.mT S.k j y) (hS S) z ∨ Bp (up (hS S) S.mT S.k j y) (hS S) μ z := by
  obtain ⟨d, hd, hz'⟩ := parent_offset S hj z
  have hp : Bm (up (hS S) S.mT S.k j (parent S j z)) (hS S) z := by
    have := bm_ofs (y := up (hS S) S.mT S.k j (parent S j z))
      (four_mul_add_two_le_nn _ _ _ _ hj) hd
    rwa [← hz'] at this
  obtain ⟨_, _, hu⟩ := S.unique_cell (Nat.succ_le_of_lt hj)
    (SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj.le z))
  have key {y' : Site (nn (hS S) S.mT S.k (j + 1))}
      (h : levelPoint S j z ∈ S.Δy (j + 1, levelPoint S (j + 1) y')) : parent S j z = y' :=
    RetainedGauge.levelPoint_injective S (j + 1) ((hu _ ⟨levelPoint_mem_lattice S hj _,
      parent_cell S hj z⟩).trans (hu _ ⟨levelPoint_mem_lattice S hj _, (S.mem_Δy.1 h).1⟩).symm)
  rw [bp_up_iff hj]
  refine hz.imp (fun h ↦ (key h).subst (motive := fun y ↦ Bm (up _ _ _ j y) _ z) hp) fun h ↦ ?_
  rw [SFBounds.bend_eq_step, ← levelPoint_step S hj] at h
  exact (key h).subst (motive := fun y ↦ Bm (up _ _ _ j y) _ z) hp

end RetainedGauge

namespace SequenceOperators

open MultiscaleAverages SequenceAverages RetainedUnit RetainedInteriorStraddling
  RetainedInteriorParentChain

variable {S : SeqDom}

/-- **At the trivial configuration the lift `I_c` is the spread of the datum at `c`**
(`SequenceAverages.layerLift`). -/
theorem bondLift_one (c : LBond S) : bondLift (N := N) S 1 c = layerLift S c := by
  rw [bondLift, layerLift, compLift_one c.2.1]

/-! ### The condition on the coarser bonds -/

/-- **`Q I_c Z = 1_c Z` fails for a bond `c` in the blocks of a bond `c'` of the next layer** (Core,
`def:chain-fields`, where it is stated for every bond `c`): at `U = 1` the average at a bond `c'` in
the direction of `c` does not vanish on `I_c Z`, `Z ≠ 0`.  Such pairs occur at the
boundary of every domain (`exists_inBlocks_of_nonempty_compl`). -/
theorem Qseq_one_bondLift_ne_zero {c c' : LBond S} (hj : c'.1.1 = c.1.1 + 1)
    (hμ : c'.1.2.2 = c.1.2.2) (hcc' : InBlocks S c c') {Z : Mat} (hZ : Z ≠ 0) :
    Qseq S (fun _ ↦ True) logM 1 (bondLift S 1 c Z) c' ≠ 0 := by
  have hlog : LogM ((1 : GLN) : Mat) = 0 := by rw [Units.val_one, LogM_one]
  have hQ : Qcomp (hS S) S.mT S.k (fun _ ↦ True) logM 1 c.1.1 (bondLift S 1 c Z) =
      bondSingle S c Z := Qcomp_one_compLift c.2.1 _
  obtain ⟨⟨j', y', μ'⟩, hc'⟩ := c'
  obtain rfl : j' = c.1.1 + 1 := hj
  obtain rfl : μ' = c.1.2.2 := hμ
  have hjk : c.1.1 < S.k := hc'.1
  have hy' : levelPoint S (c.1.1 + 1) (crd S (c.1.1 + 1) y') = y' :=
    levelPoint_crd S hc'.1 hc'.2.1
  have hc := levelPoint_crd S c.2.1 c.2.2.1
  change Qcomp (hS S) S.mT S.k (fun _ ↦ True) logM 1 (c.1.1 + 1) (bondLift S 1 c Z) c.1.2.2
    (crd S (c.1.1 + 1) y') ≠ 0
  rw [Qcomp_succ, LinearMap.comp_apply, hQ, Mpow_one hlog]
  refine Qstep_one_ne_zero (four_h_le_nn S hjk) (w := crd S c.1.1 c.1.2.1)
    ⟨bm_or_bp_of_mem_blocks hjk ?_, bm_or_bp_of_mem_blocks hjk ?_⟩ hZ fun z ↦ ?_
  · rw [hy', hc]
    exact hcc'.1
  · rw [hy', levelPoint_step S c.2.1, hc, ← SFBounds.bend_eq_step]
    exact hcc'.2
  · rw [bondSingle_apply, Pi.single_eq_same, Pi.single_apply]

/-- **Bonds of a layer in the blocks of the bonds of the next layer** (Core `eq:separation`,
`eq:layers`): if `Ω_{j+1}` is neither empty nor the whole torus, there are bonds `c` of the layer
`j` and `c'` of the layer `j + 1`, in one direction, with `c` in the blocks of `c'`.  The bond `c'`
crosses the boundary of `Ω_{j+1}`, and `c` starts at the centre of the block outside. -/
theorem exists_inBlocks_of_nonempty_compl (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {j : ℕ}
    (hj : j < S.k) (hΩ : (S.Ω (j + 1)).Nonempty) (hΩ' : (S.Ω (j + 1))ᶜ.Nonempty) :
    ∃ c c' : LBond S, c.1.1 = j ∧ c'.1.1 = j + 1 ∧ c'.1.2.2 = c.1.2.2 ∧ InBlocks S c c' := by
  have hL := S.three_le_L
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsj : sp S.L S.k (j + 1) = S.L * sp S.L S.k j := SeqDom.sp_succ S.L S.k j
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast hL
  -- a bond of `T^{(j+1)}` with one end in `Ω_{j+1}` and one outside
  obtain ⟨y, μ, hy⟩ := exists_boundary_bond
    (A := {y : Site (nn (hS S) S.mT S.k (j + 1)) | levelPoint S (j + 1) y ∈ S.Ω (j + 1)})
    (by
      obtain ⟨x, hx⟩ := hΩ
      rw [S.Ω_eq_cells hj] at hx
      obtain ⟨t, ⟨ht, htΩ⟩, -⟩ := Set.mem_iUnion₂.1 hx
      exact ⟨crd S (j + 1) t, by rwa [Set.mem_ofPred_eq, levelPoint_crd S hj ht]⟩)
    (by
      obtain ⟨x, hx⟩ := hΩ'
      obtain ⟨t, ht, hxt⟩ := Δ_cover (L := S.L) (k := S.k) (m := S.mT) S.Lpos (j + 1) x
      refine ⟨crd S (j + 1) t, fun h ↦ hx (S.Δ_subset_Ω hj ht ?_ hxt)⟩
      rwa [Set.mem_ofPred_eq, levelPoint_crd S hj ht] at h)
  simp only [Set.mem_ofPred_eq] at hy
  have hstep := levelPoint_step S hj y μ
  rw [← SFBounds.bend_eq_step] at hstep
  have hd := S.dist_bend (j + 1) (levelPoint S (j + 1) y) μ
  rw [← hstep] at hd
  -- its inner end `p` and its outer end `q`
  obtain ⟨p, q, hp, hq, hpq, hends, hblock⟩ : ∃ p q : Site (nn (hS S) S.mT S.k (j + 1)),
      levelPoint S (j + 1) p ∈ S.Ω (j + 1) ∧ levelPoint S (j + 1) q ∉ S.Ω (j + 1) ∧
      dist (levelPoint S (j + 1) q) (levelPoint S (j + 1) p) ≤ sp S.L S.k (j + 1) ∧
      (∀ P : Tor (ellT S.L S.mT) → Prop, P (levelPoint S (j + 1) p) → P (levelPoint S (j + 1) q) →
        P (levelPoint S (j + 1) y) ∧ P (levelPoint S (j + 1) (y + unit _ μ))) ∧
      S.Δy (j + 1, levelPoint S (j + 1) q) ⊆ S.blocks (j + 1) (levelPoint S (j + 1) y) μ := by
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨y, _, h1, h2, by rwa [dist_comm], fun P h h' ↦ ⟨h, h'⟩, fun x hx ↦ .inr (by
        rwa [← hstep])⟩
    · exact ⟨_, y, h1, h2, hd, fun P h h' ↦ ⟨h', h⟩, fun x hx ↦ .inl hx⟩
  -- it is a bond of the layer `j + 1`
  have hp2 : levelPoint S (j + 1) p ∉ S.Ω (j + 2) := fun h ↦ by
    have hjk : j + 2 ≤ S.k := by
      by_contra hjk
      rw [S.Ω_top (j + 2) (by omega)] at h
      exact h
    refine hq (S.layer_bonds_i_four hRM hjk h (hpq.trans ?_))
    rw [show sp S.L S.k (j + 2) = S.L * sp S.L S.k (j + 1) from SeqDom.sp_succ S.L S.k (j + 1)]
    nlinarith [Lattices.sp_pos (k := S.k) S.Lpos (j + 1)]
  have hq2 : levelPoint S (j + 1) q ∉ S.Ω (j + 2) := fun h ↦ hq (S.Ω_succ (j + 1) h)
  have hc' : IsLayerBond S (j + 1, levelPoint S (j + 1) y, μ) := by
    refine ⟨hj, levelPoint_mem_lattice S hj y, ?_, ?_⟩
    · rw [← levelPoint_step S hj]
      exact hy.elim (fun h ↦ .inl h.1) fun h ↦ .inr h.1
    · rw [← levelPoint_step S hj]
      exact hends (· ∉ S.Ω (j + 2)) hp2 hq2
  -- the bond of `T^{(j)}` from the centre of the block of the outer end
  have hin (i : ℤ) (hi : |i| ≤ 1) : InM (hS S) (Pi.single μ i) := fun σ ↦ by
    have : 1 ≤ hS S := by simp only [hS]; omega
    rw [abs_le] at hi
    rcases eq_or_ne σ μ with rfl | hσ
    · rw [Pi.single_eq_same]; omega
    · rw [Pi.single_eq_of_ne hσ]; omega
  have hw0 : ofs (up (hS S) S.mT S.k j q) (Pi.single μ 0) = up (hS S) S.mT S.k j q := by
    rw [Pi.single_zero, ofs_zero]
  have hw1 : ofs (up (hS S) S.mT S.k j q) (Pi.single μ 1) = up (hS S) S.mT S.k j q + unit _ μ :=
    by simpa only [zero_add, ofs_zero] using ofs1 (up (hS S) S.mT S.k j q) 0 μ
  have hstep' := levelPoint_step S hj.le (up (hS S) S.mT S.k j q) μ
  have hcell (i : ℤ) (hi : |i| ≤ 1) :
      levelPoint S j (ofs (up (hS S) S.mT S.k j q) (Pi.single μ i)) ∈
        S.Δy (j + 1, levelPoint S (j + 1) q) ∧
      levelPoint S j (ofs (up (hS S) S.mT S.k j q) (Pi.single μ i)) ∉ S.Ω (j + 1) :=
    ⟨S.mem_Δy.2 ⟨child_mem_parent_cell S hj q _ (hin i hi),
      SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj.le _)⟩, fun h ↦
      hq ((levelPoint_ofs_up_mem_Ω_succ_iff S hj q (hin i hi)).1 h)⟩
  have h0 := hcell 0 (by simp)
  have h1 := hcell 1 (by simp)
  rw [hw0] at h0
  rw [hw1, hstep'] at h1
  have hc : IsLayerBond S (j, levelPoint S j (up (hS S) S.mT S.k j q), μ) := by
    refine ⟨hj.le, levelPoint_mem_lattice S hj.le _, .inl ?_, h0.2, h1.2⟩
    rw [levelPoint_up S hj]
    exact S.layer_bonds_i_four hRM hj hp (hpq.trans (by nlinarith))
  refine ⟨⟨_, hc⟩, ⟨_, hc'⟩, rfl, rfl, rfl, hblock h0.1, hblock ?_⟩
  rw [SFBounds.bend_eq_step]
  exact h1.1

/-- **`Q I_c Z = 1_c Z` fails for some bond `c` in every sequence with a domain `Ω_{j+1}` which is
neither empty nor the whole torus** (Core, `def:chain-fields`, "The composition `I_c` thus
satisfies `Q_c I_c Z = 1_c Z`"), at `U = 1`: the average of `I_c Z` is not `0` at a bond of the
layer `j + 1`.  The separation of the sequences of the Core gives `RM ≥ 4L`. -/
theorem exists_Qseq_one_bondLift_ne_zero (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {j : ℕ}
    (hj : j < S.k) (hΩ : (S.Ω (j + 1)).Nonempty) (hΩ' : (S.Ω (j + 1))ᶜ.Nonempty) :
    ∃ c c' : LBond S, c.1.1 = j ∧ c'.1.1 = j + 1 ∧ ∀ Z : Mat, Z ≠ 0 →
      Qseq S (fun _ ↦ True) logM 1 (bondLift S 1 c Z) c' ≠ 0 := by
  obtain ⟨c, c', hc, hc', hμ, h⟩ := exists_inBlocks_of_nonempty_compl hRM hj hΩ hΩ'
  exact ⟨c, c', hc, hc', fun Z hZ ↦ Qseq_one_bondLift_ne_zero (by rw [hc, hc']) hμ h hZ⟩

end SequenceOperators

end CoreLean
