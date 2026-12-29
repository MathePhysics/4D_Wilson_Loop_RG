module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.LocalisationGrid
public import CoreLean.WilsonLoop.Core.StepMoveComplex
public import CoreLean.WilsonLoop.Core.StepRemainder
public import CoreLean.WilsonLoop.Core.UnitAverage
public import CoreLean.WilsonLoop.Core.WalkParameterBound

/-!
# The reach of the move of a step and the walk cubes near `𝒪`

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:remainder-local`: the move
`B'(A)` of a step reads the fluctuation `A` "within the distance `2La_n` of the bond" ("The
fluctuation"), and at the end of "The parameters": "if the first end `z` of a bond of `𝖻(𝒪)` lies
in `Z(σ)`, it belongs to some `□̃⁴` with `□̃⁹ ⊂ Y(σ)`.  This walk cube has index `n`, since one of
smaller index would have a point outside `Ω_n` within `6M_w a_n` of `z`, contrary to
`eq:separation`.  Thus `dist_∞(z, Y(σ)^c) ≥ 5M_w a_n`".  This file proves these three facts, and
from them that the bonds which the move reads at a bond whose first end lies in `Z(σ)` have both
ends in `Y(σ)`.

## Main statements

* `CoreLean.WilsonLoop.dinf_unitCentralBond_scaleSite_le`: the first end of the central bond
  `b_0(c)` lies within `⌊L/2⌋` of `L c_-`.
* `CoreLean.WilsonLoop.DomainSeq.dinf_le_of_mem_stepMoveReads`: the ends of a bond read by the
  move at a bond `c` of `T^{(n)}` lie within `2L` of `c_-`, in the units `a_n`.
* `CoreLean.WilsonLoop.DomainSeq.exists_mem_Ω_of_mem_stepStarBond`: a bond of `𝖻^*(𝒪)`, as the
  move reads it, has an end in `𝒪 = Ω_{n+1}`.
* `CoreLean.WalkFamilies.index_eq_of_dist_cubeC_le`: a cube `□ ∈ 𝒟` of the walk sequence of the
  old sequence with a point near its centre and near `Ω_{n+1}` has the index `n` (`eq:separation`);
  `CoreLean.WalkFamilies.index_eq_of_mem_enl` for a site of `□̃^r`.
* `CoreLean.WilsonLoop.DomainSeq.mem_ySigma_of_mem_stepMoveReads`: the ends of the bonds which the
  move reads at a bond with first end in `Z(σ)` lie in `Y(σ)`, and
  `CoreLean.WilsonLoop.StepLocalisationGrid.mem_ySigma_of_mem_stepMoveReads` on the grid of a step.

## Implementation notes

The index lemma is stated for upstream's walk sequence of any sequence of domains (`walkSeq`), with
a point within `ρ M_w a_j` of the centre of the cube, for any real `ρ`, and a point of `Ω_{n+1}`.
Upstream's `WalkFamilies.index_eq_of_hW` (a point of the support of `h_□`, within `⅔M_w a_j` of
the centre, at the first end of a bond of `𝖻(𝒪)`) is the same argument at `ρ = ⅔`, and can be
derived from `index_eq_of_dist_cubeC_le` in a change to upstream's file.

## References

* Core, the proof of `lem:remainder-local` ("The fluctuation", "The parameters"), `eq:separation`,
  `def:walk-cubes`, `prop:parameter-field`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages WalkLocal WalkBridge RetainedUnit Blocks

/-! ### The walk cubes near `Ω_{n+1}` -/

namespace WalkFamilies

variable {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
  {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD}

local notation "Wk" => walkSeq S n mw hmw hC

/-- **A walk cube near `Ω_{n+1}` has the index `n`** (Core, the proof of `lem:remainder-local`,
"The parameters"; `eq:separation`; the argument of upstream's `index_eq_of_hW`): for a cube
`□ ∈ 𝒟` of the walk sequence of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` of `S`, a point `y` of the torus
within `ρ M_w a_j` of the centre of `□` (`j` the index of `□`) and a point `x'` of `Ω_{n+1}` with
`(ρ + 1) M_w a_n + L |y - x'| ≤ L · R M a_n`, the index of `□` is `n`.  A cube of `𝒟` has an index
`j ≤ n`; if `j < n`, its cell has a point outside `Ω_{j+1} ⊃ Ω_n` within `M_w a_j ≤ M_w a_n / L`
of its centre, hence within `(ρ + 1) M_w a_n / L + |y - x'| ≤ RMa_n` of `x'`, against the
separation of `Ω_n^c` and `Ω_{n+1}`. -/
theorem index_eq_of_dist_cubeC_le (hn : n < S.k) {q : Cube (Wk) hM hR}
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) {ρ : ℝ} {y : Tor (ellT S.L S.mT)}
    (hy : @dist (Tor (ellT S.L S.mT)) _ y (cubeC (S := Wk) hM hR (q := q)) ≤ ρ * sM (Wk) q.1)
    {x' : Tor (ellT S.L S.mT)} (hx' : x' ∈ S.Ω (n + 1))
    (hd : (ρ + 1) * sM (Wk) n + S.L * @dist (Tor (ellT S.L S.mT)) _ y x' ≤
      S.L * (((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n)) :
    (q.1 : ℕ) = n := by
  have hT : (Wk).Ω (n + 1) = ∅ := by
    change (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
    exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
  have hjn : (q.1 : ℕ) ≤ n := scale_le_of_inD hT hq
  obtain ⟨G₀, -, hGc, -, hGn⟩ := (isWalkCube_of_InD hM hR (inD_of_inDdir _ hM hR hD hq)).cellb
  refine le_antisymm hjn (not_lt.1 fun hlt ↦ ?_)
  -- `ρ ≥ 0`, since `y` lies within `ρ M_w a_j` of the centre
  have hρ : 0 ≤ ρ := le_of_mul_le_mul_right (by rw [zero_mul]; exact dist_nonneg.trans hy)
    (sM_pos (S := Wk) _)
  -- a point of the cell outside `Ω_n`
  obtain ⟨p, hpc, hpn⟩ := Set.not_subset.1 hGn
  have hpn' : p ∉ S.Ω n := fun hp ↦ hpn <| by
    change p ∈ (if (q.1 : ℕ) + 1 ≤ n then S.Ω ((q.1 : ℕ) + 1) else ∅)
    split_ifs with h
    · exact S.Ω_anti h hp
    · exact absurd hlt h
  have hpd : @dist (Tor (ellT S.L S.mT)) _ p (cubeC (S := Wk) hM hR (q := q)) ≤ sM (Wk) q.1 :=
    Metric.mem_closedBall.1 (hGc hpc)
  -- `L M_w a_j ≤ M_w a_n`
  have hj : (S.L : ℝ) * sM (Wk) q.1 ≤ sM (Wk) n := by
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have e : sM (Wk) ((q.1 : ℕ) + 1) = ((Wk).L : ℝ) * sM (Wk) q.1 := sM_succ _
    have h : sM (Wk) ((q.1 : ℕ) + 1) ≤ sM (Wk) n := by
      unfold sM sp
      gcongr
      all_goals first | exact hlt | (unfold eta; positivity)
    exact e.symm.trans_le h
  have hs := S.sep n (by omega) hn ⟨p, hpn'⟩ ⟨x', hx'⟩
  have hsd := setDist_le (A := (S.Ω n)ᶜ) (B := S.Ω (n + 1)) hpn' hx'
  have a1 := dist_triangle (α := Tor (ellT S.L S.mT)) p (cubeC (S := Wk) hM hR (q := q)) x'
  have a2 := dist_triangle_left (α := Tor (ellT S.L S.mT)) (cubeC (S := Wk) hM hR (q := q)) x' y
  have hpx : @dist (Tor (ellT S.L S.mT)) _ p x' ≤
      (ρ + 1) * sM (Wk) q.1 + @dist (Tor (ellT S.L S.mT)) _ y x' := by
    linarith
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have h2 : (ρ + 1) * ((S.L : ℝ) * sM (Wk) q.1) ≤ (ρ + 1) * sM (Wk) n :=
    mul_le_mul_of_nonneg_left hj (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hpx hL0.le
  have h4 : (S.L : ℝ) * (((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) <
      (S.L : ℝ) * @dist (Tor (ellT S.L S.mT)) _ p x' :=
    mul_lt_mul_of_pos_left (hs.trans_le hsd) hL0
  nlinarith

/-- **A walk cube with a site of `□̃^r` near `Ω_{n+1}` has the index `n`**
(`index_eq_of_dist_cubeC_le` at `ρ = r + 1`): for a site `x` of `□̃^r` and a point `x'` of
`Ω_{n+1}` with `(r + 2) M_w a_n + L |x - x'| ≤ L · R M a_n`. -/
theorem index_eq_of_mem_enl (hn : n < S.k) {q : Cube (Wk) hM hR}
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) {r : ℕ}
    {x : Site (SequenceAverages.N0 (Wk))} (hx : x ∈ enl q r)
    {x' : Tor (ellT S.L S.mT)} (hx' : x' ∈ S.Ω (n + 1))
    (hd : ((r : ℝ) + 2) * sM (Wk) n + S.L * @dist (Tor (ellT S.L S.mT)) _ ((Wk).ef x) x' ≤
      S.L * (((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n)) :
    (q.1 : ℕ) = n :=
  index_eq_of_dist_cubeC_le hn hq (ρ := (r : ℝ) + 1) hx hx' (by rwa [add_assoc, one_add_one_eq_two])

end WalkFamilies

namespace WilsonLoop

/-! ### The reach of the move -/

/-- **The first end of the central bond `b_0(c)` lies within `⌊L/2⌋` of `L c_-`** (Core,
`def:block-paths`): it is `L c_- + ⌊L/2⌋ e_μ`. -/
theorem dinf_unitCentralBond_scaleSite_le {L m : ℕ} [NeZero (L * m)] (c : Fin 4 × Site m) :
    dinf (unitCentralBond L c).2 (scaleSite L c.2) ≤ L / 2 := by
  refine dinf_le_iff.2 fun σ ↦ ?_
  have e : (unitCentralBond L c).2 σ - scaleSite L c.2 σ =
      (((if σ = c.1 then L / 2 else 0 : ℕ) : ℤ) : ZMod (L * m)) := by
    simp only [unitCentralBond_snd_eq, scaleSite]
    rw [Nat.cast_add, Int.cast_natCast, add_sub_cancel_left]
  rw [e]
  refine (cd_intCast_le _).trans ?_
  rw [Int.natAbs_natCast]
  split_ifs <;> omega

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {n : ℕ}
  (hn : n + 1 ≤ S.k)

/-- **The ends of a bond read by the move lie within `2L` of the bond** (Core, the proof of
`lem:remainder-local`, "The fluctuation": the value of `𝔟` at a bond "depends on `A` within the
distance `2La_n` of the bond only"): for a bond `b` of `𝖻^*(𝒪)` which the move reads at a bond `c`
of `T^{(n)}` (`stepMoveReads`), both ends of `b` lie within `2L` of `c_-` in `T^{(n)}`.  Either
`b = c`, or `c` is the central bond of a bond `c₀` of `𝖼(𝒪)` and the ends of `b` lie in the two
blocks of `c₀`, within `3⌊L/2⌋ + 1` of `L c₀₋`, while `c_-` lies within `⌊L/2⌋` of it. -/
theorem dinf_le_of_mem_stepMoveReads {c : Fin 4 × Site (S.cellNum n)}
    {β : (D.stepCoordinateSets n hn).starBonds} (hβ : β ∈ D.stepMoveReads n hn c) :
    dinf (D.stepStarBond n hn β).1.2 c.2 ≤ 2 * S.L ∧
      dinf ((D.stepStarBond n hn β).1.2 + unit _ (D.stepStarBond n hn β).1.1) c.2 ≤ 2 * S.L := by
  have hL := S.L_mul_cellNum_succ (j := n) (by omega)
  have hb : (D.stepStarBond n hn β).1 =
      ((β : Fin 4 × Site (S.L * S.cellNum (n + 1))).1,
        (β : Fin 4 × Site (S.L * S.cellNum (n + 1))).2.cast hL) := rfl
  rw [hb]
  dsimp only
  rw [← Site.cast_add_unit hL, ← Site.cast_cast_symm hL c.2, dinf_cast, dinf_cast]
  have : NeZero (S.L * S.cellNum (n + 1)) :=
    ⟨Nat.mul_ne_zero S.L_pos.ne' (by have := S.three_le_cellNum_succ hn; omega)⟩
  rcases hβ with h | ⟨c₀, -, hcb, h₁, h₂⟩
  · rw [h]
    refine ⟨by simp, ?_⟩
    exact (dinf_add_unit _ _).trans (by have := S.L_pos; omega)
  · have : NeZero (S.cellNum (n + 1)) := ⟨by have := S.three_le_cellNum_succ hn; omega⟩
    have hz : c.2.cast hL.symm = (unitCentralBond S.L c₀).2 := by rw [hcb]
    have h0 := dinf_unitCentralBond_scaleSite_le (L := S.L) c₀
    have hL2 : 4 * (S.L / 2) + 1 ≤ 2 * S.L := by obtain ⟨a, ha⟩ := S.odd_L; omega
    have hw (v : Site (S.L * S.cellNum (n + 1))) (hv : blockPair S.L c₀.1 c₀.2 v) :
        dinf v (c.2.cast hL.symm) ≤ 2 * S.L := by
      have h3 := dinf_scaleSite_le_of_blockPair hv
      rw [hz]
      refine (dinf_triangle _ (scaleSite S.L c₀.2) _).trans ?_
      rw [dinf_comm (scaleSite S.L c₀.2)]
      omega
    exact ⟨hw _ h₁, hw _ h₂⟩

/-- **A bond read by the move has an end in `𝒪 = Ω_{n+1}`**: it is a bond of `𝖻^*(𝒪)`, which meets
`𝒪` (`Scales.stepStarBonds_subset`). -/
theorem exists_mem_Ω_of_mem_stepStarBond (β : (D.stepCoordinateSets n hn).starBonds) :
    (S.cells n (by omega)).centre (D.stepStarBond n hn β).1.2 ∈ D.Ω (n + 1) ∨
      (S.cells n (by omega)).centre ((D.stepStarBond n hn β).1.2 +
        unit _ (D.stepStarBond n hn β).1.1) ∈ D.Ω (n + 1) :=
  Scales.mem_bondsMeeting.1 (S.stepStarBonds_subset n hn _ (D.stepStarBond n hn β).2)

/-! ### The ends of the bonds read by the move at a bond of `Z(σ)` -/

/-- The numbers of the index argument of `mem_ySigma_of_mem_stepMoveReads`: with `M ≥ 1`,
`L ≥ 1`, `R_w ≥ 12L` and a distance `d ≤ 2La`, `6Ma + Ld ≤ L R_w M a`. -/
private theorem six_mul_add_mul_le {L M Rw a d : ℝ} (hL : 1 ≤ L) (hM : 1 ≤ M) (ha : 0 < a)
    (hd : d ≤ 2 * L * a) (hR : 12 * L ≤ Rw) : 6 * (M * a) + L * d ≤ L * (Rw * (M * a)) := by
  have hP : 0 ≤ M * a := by positivity
  have hLL : 1 ≤ L * L := by nlinarith
  have h6 : M * a ≤ L * L * (M * a) := le_mul_of_one_le_left hP hLL
  have ha' : a ≤ M * a := le_mul_of_one_le_left ha.le hM
  have hLd : L * d ≤ 2 * (L * L * (M * a)) := by nlinarith
  have h12 : 12 * L * (L * (M * a)) ≤ Rw * (L * (M * a)) :=
    mul_le_mul_of_nonneg_right hR (by positivity)
  have hLLP : 0 ≤ L * L * (M * a) := by positivity
  linear_combination 6 * h6 + hLd + 4 * hLLP + h12

/-- The numbers of the margin in `mem_ySigma_of_mem_stepMoveReads`: a point within `2La` of a
point within `5Ma` of a centre, with `L ≤ M`, lies within `10Ma` of it. -/
private theorem add_le_ten_mul {L M a d₁ d₂ : ℝ} (hL : 0 ≤ L) (hLM : L ≤ M) (ha : 0 ≤ a)
    (h₁ : d₁ ≤ 2 * L * a) (h₂ : d₂ ≤ 5 * (M * a)) : d₁ + d₂ ≤ 10 * (M * a) := by
  have := mul_le_mul_of_nonneg_right hLM ha
  nlinarith [mul_nonneg hL ha]

variable [NeZero R] {w : ℕ} (hw : w ≤ e)

local notation "Wseq" => WalkFamilies.walkSeq D.toSeqDom n w hw (retained_base_cells hw)

/-- **The bonds which the move reads at a bond of `Z(σ)` have both ends in `Y(σ)`** (Core, the end
of the proof of `lem:remainder-local`, "The parameters"): on the walk sequence of the old sequence
of a step, with the block size `M_w = L^w ≥ 12` and the separation `R_w ≥ 12L` of the walks, if
the first end `z` of a bond `c` of `T^{(n)}` lies in `Z(σ)` (`ZSigma`) for some centre `Y_c` and
parameter cubes `σ` of any exponent `m`, then every bond which the move reads at `c`
(`stepMoveReads`) has both ends in `Y(σ)`.  The point `z` lies in `□̃⁴` for a cube `□ ∈ 𝒟` with
`□̃⁹ ⊂ Y(σ)`; the read bond lies within `2La_n` of `z` and meets `𝒪`, so `□` has the index `n`
(`WalkFamilies.index_eq_of_mem_enl`), and its ends lie within `5M_w a_n + 2La_n ≤ 10M_w a_n` of
the centre of `□`, in `□̃⁹`. -/
theorem mem_ySigma_of_mem_stepMoveReads
    {hM : 12 ≤ (Wseq).L ^ (Wseq).mM} {hR : 12 * (Wseq).L ≤ (Wseq).R}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet (Wseq) hM hR ΩD) {m : ℕ} {Yc σ : Set (Tor (ellT S.L S.mT))}
    {c : Fin 4 × Site (S.cellNum n)}
    (hc : S.emb ((S.cells n (by omega)).centre c.2) ∈ WalkFamilies.ZSigma hD m n Yc σ)
    {β : (D.stepCoordinateSets n hn).starBonds} (hβ : β ∈ D.stepMoveReads n hn c) :
    ((S.cells n (by omega)).centre (D.stepStarBond n hn β).1.2).cast D.size_eq_N0 ∈
        WalkFamilies.YSigma (S := Wseq) m n Yc σ ∧
      ((S.cells n (by omega)).centre ((D.stepStarBond n hn β).1.2 +
          unit _ (D.stepStarBond n hn β).1.1)).cast D.size_eq_N0 ∈
        WalkFamilies.YSigma (S := Wseq) m n Yc σ := by
  obtain ⟨q, hq, hq9, x, hx4, hxz⟩ := hc
  obtain ⟨hd₁, hd₂⟩ := D.dinf_le_of_mem_stepMoveReads hn hβ
  have hsp0 : 0 < sp S.L S.k n := S.sp_eq_spacing n ▸ S.spacing_pos n
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  -- the distances on the torus, in the units `a_n`
  have hdist (u : Site (S.cellNum n)) (hu : dinf u c.2 ≤ 2 * S.L) :
      dist (S.emb ((S.cells n (by omega)).centre u)) ((Wseq).ef x) ≤ 2 * S.L * sp S.L S.k n := by
    rw [hxz, Scales.dist_emb_centre_cells, S.sp_eq_spacing]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (S.spacing_pos n).le
  -- `M_w ≥ 12` forces `w ≥ 1`, so `M_w = L^w ≥ L`
  have hw1 : 1 ≤ w := by
    by_contra h
    change 12 ≤ S.L ^ w at hM
    rw [show w = 0 by omega, pow_zero] at hM
    omega
  have hLM : (S.L : ℝ) ≤ ((S.L ^ w : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_self_pow (by omega) S.L
  -- the separation: `R M = R_w M_w` (`retainedBaseReblock_R_mul_pow_mM`), with `R_w ≥ 12L` from
  -- the index `hR` of the grid
  have hRM : ((R * S.L ^ e : ℕ) : ℝ) = ((Wseq).R : ℝ) * ((S.L ^ w : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]
    exact congrArg _ (retainedBaseReblock_R_mul_pow_mM (oldSeq D.toSeqDom n) hw
      (retained_base_cells hw)).symm
  have hR' : 12 * (S.L : ℝ) ≤ ((Wseq).R : ℝ) := by exact_mod_cast hR
  -- the walk cube has the index `n`
  have hq9' : (q.1 : ℕ) = n := by
    obtain ⟨u, hu, hΩ⟩ : ∃ u : Site (S.cellNum n), dinf u c.2 ≤ 2 * S.L ∧
        (S.cells n (by omega)).centre u ∈ D.Ω (n + 1) := by
      rcases D.exists_mem_Ω_of_mem_stepStarBond hn β with h | h
      · exact ⟨_, hd₁, h⟩
      · exact ⟨_, hd₂, h⟩
    refine WalkFamilies.index_eq_of_mem_enl (S := D.toSeqDom) (show n < S.k by omega) hq hx4
      (x' := S.emb ((S.cells n (by omega)).centre u)) (Scales.emb_mem_toTorus.2 hΩ) ?_
    change ((4 : ℕ) + 2 : ℝ) * (((S.L ^ w : ℕ) : ℝ) * sp S.L S.k n) +
        (S.L : ℝ) * dist ((Wseq).ef x) (S.emb ((S.cells n (by omega)).centre u)) ≤
      (S.L : ℝ) * (((R * S.L ^ e : ℕ) : ℝ) * sp S.L S.k n)
    rw [hRM, mul_assoc, show ((4 : ℕ) + 2 : ℝ) = 6 by norm_num]
    exact six_mul_add_mul_le hL1 (hL1.trans hLM) hsp0 ((dist_comm _ _).trans_le (hdist u hu)) hR'
  -- the ends lie in `□̃⁹`
  have hx4' : dist ((Wseq).ef x) (cubeC (S := Wseq) hM hR (q := q)) ≤
      5 * (((S.L ^ w : ℕ) : ℝ) * sp S.L S.k n) := by
    have h : dist ((Wseq).ef x) (cubeC (S := Wseq) hM hR (q := q)) ≤
        ((4 : ℕ) + 1 : ℝ) * sM (Wseq) q.1 := hx4
    rwa [hq9', show ((4 : ℕ) + 1 : ℝ) = 5 by norm_num] at h
  have hin (u : Site (S.cellNum n)) (hu : dinf u c.2 ≤ 2 * S.L) :
      ((S.cells n (by omega)).centre u).cast D.size_eq_N0 ∈
        WalkFamilies.YSigma (S := Wseq) m n Yc σ := by
    refine hq9 ?_
    change dist ((Wseq).ef _) _ ≤ ((9 : ℕ) + 1 : ℝ) * sM (Wseq) q.1
    rw [hq9', show ((9 : ℕ) + 1 : ℝ) = 10 by norm_num]
    have hef : (Wseq).ef (((S.cells n (by omega)).centre u).cast D.size_eq_N0) =
        S.emb ((S.cells n (by omega)).centre u) := by
      rw [D.walkSeq_ef_eq_emb hw]
      exact congrArg S.emb (Site.cast_symm_cast D.size_eq_N0 _)
    calc dist ((Wseq).ef (((S.cells n (by omega)).centre u).cast D.size_eq_N0))
          (cubeC (S := Wseq) hM hR (q := q))
        = dist (S.emb ((S.cells n (by omega)).centre u)) (cubeC (S := Wseq) hM hR (q := q)) :=
          congrArg (dist · _) hef
      _ ≤ dist (S.emb ((S.cells n (by omega)).centre u)) ((Wseq).ef x) +
          dist ((Wseq).ef x) (cubeC (S := Wseq) hM hR (q := q)) := dist_triangle _ _ _
      _ ≤ 10 * (((S.L ^ w : ℕ) : ℝ) * sp S.L S.k n) :=
          add_le_ten_mul (by positivity) hLM hsp0.le (hdist u hu) hx4'
  exact ⟨hin _ hd₁, hin _ hd₂⟩

end DomainSeq

namespace StepLocalisationGrid

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {n w p : ℕ} {hp : p + n ≤ S.mT + S.k}

/-- **The bonds which the move reads at a row of `Z(σ)` have both ends in `Y(σ)`**, on a grid of
a step which is that of the walk sequence (`StepLocalisationGrid.ofDomainSeq`), for a bond `b` of
the layer `n` of its sequence whose first end lies in `Z(σ)`: the form in which the charts of a
step use `DomainSeq.mem_ySigma_of_mem_stepMoveReads`.  The grid is given with an equation, so that
the sequence of the grid stays a projection. -/
theorem mem_ySigma_of_mem_stepMoveReads (hn : n + 1 ≤ S.k) (hw : w ≤ e)
    {P : StepLocalisationGrid S p (n := n) (by omega) (S.grid (p + n) hp)}
    (hP : P = ofDomainSeq D (by omega) hw hp) {hM : 12 ≤ P.T.L ^ P.T.mM}
    {hR : 12 * P.T.L ≤ P.T.R} {ΩD : Set (Tor (ellT P.T.L P.T.mT))} (hD : GridDirichlet P.T hM hR ΩD)
    {m : ℕ} {Yc σ : Set (Tor (ellT P.T.L P.T.mT))} {b : SequenceIndex.LBond P.T}
    (hb : b.scale = n) (hz : b.val.2.1 ∈ WalkFamilies.ZSigma hD m n Yc σ)
    {β : (D.stepCoordinateSets n hn).starBonds}
    (hβ : β ∈ D.stepMoveReads n hn (b.levelBond P.layer_eq)) :
    ((S.cells n (by omega)).centre (D.stepStarBond n hn β).1.2).cast P.size_eq ∈
        WalkFamilies.YSigma (S := P.T) m n Yc σ ∧
      ((S.cells n (by omega)).centre ((D.stepStarBond n hn β).1.2 +
          unit _ (D.stepStarBond n hn β).1.1)).cast P.size_eq ∈
        WalkFamilies.YSigma (S := P.T) m n Yc σ := by
  subst hP
  refine D.mem_ySigma_of_mem_stepMoveReads hn hw hD ?_ hβ
  exact (D.emb_centre_walkSeq_levelBond (by omega) hw b hb).symm ▸ hz

end StepLocalisationGrid

end WilsonLoop

end CoreLean
