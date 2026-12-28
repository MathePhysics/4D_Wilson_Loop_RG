module

public import CoreLean.CubeLayer
public import CoreLean.NearDerivBase
public import CoreLean.NearGraphCoord

@[expose] public section

/-! # The graph of the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`: "the cubes `□`, `□^{∼2}`, `□^{∼3}`, and `□₀ = □^{∼5}`
have the sides `2R`, `6R`, `8R`, and `12R`, the layer `j` of `𝐁_j(□₀)` contains `□^{∼4}`, and so the bonds of
`Q^{(j)}_b` are edges of the graph, while every other edge has its ends outside `□^{∼2}`"; with the points of the
vertices of FINDINGS F589 (`NearGraphCoord`).

The edges are the bonds of the layers of the minimal sequence `T = 𝐁_j(□₀)` (`zoneT` of `cube0`), the points of an
edge are those of its ends (`npt`), and the bond `⟨y, y + e_ν⟩` of `Q` is the bond `(j, y₀ + a_jy, ν)` of the layer `j`
(`nBond`), which lies in `□^{∼4} ⊂ Ω_j(□₀)` (`minimalDomain_anti`, `cube4_subset_top`). A bond of the layer `j` with an
end in `Q₁` is a bond of `Q`, since its ends are sites `y₀ + a_jy` with integer `y` (`ncoord_int`), and the bonds of the
lower layers have their ends outside `Ω_{i+1}(□₀) ⊃ □^{∼4}`.
* `minimalDomain_anti`, `cube4_ball`, `nBond`, `nearGraph`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom StepCubes RetainedNear SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The domains of the minimal sequence decrease. -/
lemma minimalDomain_anti (S : SeqDom) (m₁ mc : ℕ) (X : Set (Tor (ellT S.L S.mT))) {i i' : ℕ} (h : i ≤ i') :
    minimalDomain S m₁ mc X i' ⊆ minimalDomain S m₁ mc X i := by
  induction i', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ i' _ ih => exact (minimalDomain_succ_subset S m₁ mc X i').trans ih

variable {S : SeqDom}

lemma cube4_ball {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {w : Tor (ellT S.L S.mT)}
    (hw : ‖w - cornerPt S n k‖ ≤ 5 * stepSide S n) : w ∈ cube4 S n k := by
  have h4 : cube4 S n k = cell (2 * (((1 + 4 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 4
  rw [h4, mem_cell]; push_cast; linarith

lemma cube4_ball_not {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {w : Tor (ellT S.L S.mT)}
    (hw : w ∉ cube4 S n k) : 5 * stepSide S n < ‖w - cornerPt S n k‖ := by
  by_contra h; push Not at h; exact hw (cube4_ball hn k h)

variable {hG : G.LieInput}

/-- The ends of a bond of `Q` lie in `□^{∼4}`. -/
lemma shiftPt_cube4 {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n) {y : Fin 4 → ℤ}
    (hy : ∀ ν, |(y ν : ℝ) - 1 / 2| ≤ 4 * ngR S n j) : shiftPt n k j y ∈ cube4 S n k := by
  refine cube4_ball hnk k ((shiftPt_dist k j hy).trans ?_)
  rw [stepSide_eq_ngR S hjn]
  have := sp_pos' (S := S) j
  have := ngR_ge_one S n j
  nlinarith

/-- **The bond `(j, y₀ + a_jy, ν)` of the layer `j`** of a bond `⟨y, y + e_ν⟩` of `Q`. -/
def nBond (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (b : BondQ nq (ngR S n j)) :
    LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) :=
  ⟨(j, shiftPt (S := S) n k j b.1.1, b.1.2), by
    refine ⟨hjn.trans hnk, shiftPt_mem k hjn _, Or.inl ?_, ?_, ?_⟩
    · show shiftPt (S := S) n k j b.1.1 ∈ (if j ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) j else ∅)
      simp only [le_refl, ↓reduceIte]
      refine minimalDomain_anti S Q.P.m₁ Q.mc (cube0 S n k) (by omega : j ≤ n + 1)
        (cube4_subset_top S hnk k Q.m₁_le hM (shiftPt_cube4 hnk k hjn fun ν => ?_))
      have h := b.2.1 ν
      simpa [lpt_apply, nq_apply] using h
    · show shiftPt (S := S) n k j b.1.1 ∉
        (if j + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (j + 1) else ∅)
      intro h; simp at h
    · show _ ∉ (if j + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (j + 1) else ∅)
      intro h; simp at h; exact Set.notMem_empty _ h⟩

variable {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}

/-- **The point of `y₀ + a_jy` is `y`** for `|y − q|_∞ ⩽ 5R`. -/
lemma npt_shift (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) {y : Fin 4 → ℤ}
    (hy : ∀ ν, |(y ν : ℝ) - 1 / 2| ≤ 5 * ngR S n j) : npt S n k j (shiftPt n k j y) = lpt y := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  unfold npt
  rw [ite_eq_left_of_eq_true _ _ (eq_true ((shiftPt_dist k j hy).trans (by nlinarith)))]
  have hy2 : ∀ ν, 2 * |(y ν : ℝ)| * sp S.L S.k j < ellT S.L S.mT := fun ν => by
    have h := hy ν
    have : |(y ν : ℝ)| ≤ 5 * ngR S n j + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (y ν : ℝ) (1 / 2); rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith
    nlinarith
  congr 1
  funext ν
  rw [ncoord_shift n k j hy2 ν]

/-- **Every point lies in the cube of the side `16R`.** -/
lemma npt_mem_cube8 (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) (w : Tor (ellT S.L S.mT)) :
    npt S n k j w ∈ RetainedNear.cube nq (8 * ngR S n j) := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  unfold npt
  split_ifs with hw
  · intro i
    have e := abs_ncoord k hℓ hw i
    have h2 : ‖(w - cornerPt S n k) i‖ ≤ 7 * ngR S n j * sp S.L S.k j := (norm_le_pi_norm _ i).trans hw
    show |ncoord S n k j w i - 1 / 2| ≤ 8 * ngR S n j
    have : |ncoord S n k j w i - 1 / 2| * sp S.L S.k j ≤ 8 * ngR S n j * sp S.L S.k j := by nlinarith
    exact le_of_mul_le_mul_right this ha
  · intro i
    show |(if i = 0 then 1 / 2 + 8 * ngR S n j else 1 / 2) - 1 / 2| ≤ 8 * ngR S n j
    split_ifs
    · rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]
    · simp; linarith

/-- **A point in the cube of the side `2r ⩽ 14R` is within `ra_j` of `y_□`.** -/
lemma npt_cube_dist (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) {w : Tor (ellT S.L S.mT)} {r : ℝ}
    (hr : r < 8 * ngR S n j) (h : npt S n k j w ∈ RetainedNear.cube nq r) : ‖w - cornerPt S n k‖ ≤ r * sp S.L S.k j := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (h 1)
  unfold npt at h
  split_ifs at h with hw
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [← abs_ncoord k hℓ hw i]
    exact mul_le_mul_of_nonneg_right (h i) ha.le
  · exfalso
    have h0 := h 0
    simp only [npinf, nq_apply] at h0
    change |1 / 2 + 8 * ngR S n j - 1 / 2| ≤ r at h0
    rw [add_sub_cancel_left, abs_of_nonneg (by linarith)] at h0
    linarith

lemma shiftPt_step (y : Fin 4 → ℤ) (μ : Fin 4) :
    shiftPt n k j y + step S j μ = shiftPt n k j (y + ev μ) := by
  funext ν
  unfold shiftPt step
  simp only [Pi.add_apply]
  by_cases h : ν = μ
  · subst h
    simp only [↓reduceIte, ev, Pi.single_eq_same, Int.cast_add, Int.cast_one]
    rw [add_assoc, ← AddCircle.coe_add]; congr 2; ring
  · simp only [h, ↓reduceIte, add_zero, ev, Pi.single_eq_of_ne h]

lemma inCube_bound {R : ℝ} {b : Fin 4 → ℤ} {ν : Fin 4} (h : InCube nq (4 * R) (b, ν)) :
    (∀ i, |(b i : ℝ) - 1 / 2| ≤ 4 * R) ∧ ∀ i, |((b + ev ν) i : ℝ) - 1 / 2| ≤ 4 * R :=
  ⟨fun i => by simpa [lpt_apply, nq_apply] using h.1 i, fun i => by simpa [lpt_apply, nq_apply] using h.2 i⟩

/-- **A site of `T^{(j)}` with its point in `Q₁` is `y₀ + a_jy` with `|y − q|_∞ ⩽ 3R`.** -/
lemma near_lattice (hjn : j ≤ n) (hj : j ≤ S.k) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    {w : Tor (ellT S.L S.mT)} (hw : w ∈ S.TL j) (h : npt S n k j w ∈ RetainedNear.cube nq (3 * ngR S n j)) :
    ∃ y : Fin 4 → ℤ, w = shiftPt n k j y ∧ ∀ i, |(y i : ℝ) - 1 / 2| ≤ 3 * ngR S n j := by
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hd := npt_cube_dist k hℓ (by linarith) h
  have hw7 : ‖w - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j := hd.trans (by nlinarith)
  choose m hm using ncoord_int k hjn hj hw
  refine ⟨m, funext fun i => ?_, fun i => ?_⟩
  · rw [coe_ncoord n k j w i, hm i]; rfl
  · rw [← hm i]
    have e := abs_ncoord k hℓ hw7 i
    have h2 : ‖(w - cornerPt S n k) i‖ ≤ 3 * ngR S n j * sp S.L S.k j := (norm_le_pi_norm _ i).trans hd
    have : |ncoord S n k j w i - 1 / 2| * sp S.L S.k j ≤ 3 * ngR S n j * sp S.L S.k j := by linarith
    exact le_of_mul_le_mul_right this ha

lemma step_mem_TL (j : ℕ) (μ ν : Fin 4) : step S j μ ν ∈ LatC (ellT S.L S.mT) (sp S.L S.k j) := by
  unfold step
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- **The graph of the near function** (see the module documentation). -/
def nearGraph (Q : PairSetting hG S) (hnk : n ≤ S.k) (hjn : j ≤ n)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) :
    NCGraph nq (ngR S n j) (LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk))) where
  src c := npt S n k j c.val.2.1
  tgt c := npt S n k j (c.val.2.1 + step (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) c.val.1 c.val.2.2)
  bond := nBond Q hnk k hjn hM
  bond_inj := by
    intro b b' h
    have h1 := congrArg (fun c : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) =>
      npt S n k j c.val.2.1) h
    have h2 := congrArg (fun c : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) => c.val.2.2) h
    simp only [nBond] at h1 h2
    have hR := ngR_ge_one S n j
    rw [npt_shift k hℓ fun ν => (by linarith [(inCube_bound b.2).1 ν]),
      npt_shift k hℓ fun ν => (by linarith [(inCube_bound b'.2).1 ν])] at h1
    refine Subtype.ext (Prod.ext (funext fun i => ?_) h2)
    have := congrArg (fun p : P => p i) h1
    simp only [lpt_apply] at this
    exact_mod_cast this
  src_bond b := by
    have hR := ngR_ge_one S n j
    exact npt_shift k hℓ fun ν => (by linarith [(inCube_bound b.2).1 ν])
  tgt_bond b := by
    have hR := ngR_ge_one S n j
    show npt S n k j (shiftPt n k j b.1.1 + step S j b.1.2) = _
    rw [shiftPt_step k]
    exact npt_shift k hℓ fun ν => (by linarith [(inCube_bound b.2).2 ν])
  other := by
    intro c hc
    have hj := hjn.trans hnk
    have ha := sp_pos' (S := S) j
    have hR := ngR_ge_one S n j
    have hstep := stepSide_eq_ngR S hjn
    -- the scale of an edge is at most `j`
    have hle : c.val.1 ≤ j := by
      by_contra hgt
      rcases c.2.2.2.1 with h | h
      · have h' : c.val.2.1 ∈ (if c.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) c.val.1 else ∅) := h
        rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h'; exact h'
      · have h' : _ ∈ (if c.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) c.val.1 else ∅) := h
        rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h'; exact h'
    rcases lt_or_eq_of_le hle with hlt | hcj
    · -- the lower layers: both ends outside `□^{∼4}`
      have hfar : ∀ x : Tor (ellT S.L S.mT), x ∉ (if c.val.1 + 1 ≤ j then
          minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (c.val.1 + 1) else ∅) →
          npt S n k j x ∉ RetainedNear.cube nq (3 * ngR S n j) := fun x hx hin => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at hx
        have h5 := cube4_ball_not hnk k fun h4 => hx (minimalDomain_anti S Q.P.m₁ Q.mc (cube0 S n k)
          (by omega : c.val.1 + 1 ≤ n + 1) (cube4_subset_top S hnk k Q.m₁_le hM h4))
        have h3 := npt_cube_dist k hℓ (by linarith) hin
        rw [hstep] at h5
        nlinarith
      exact ⟨hfar _ c.2.2.2.2.1, hfar _ c.2.2.2.2.2⟩
    · -- the layer `j`: an edge with an end in `Q₁` is a bond of `Q`
      have hpt : (c.val.2.1 : Tor (ellT S.L S.mT)) ∈ S.TL j := by
        have h := c.2.2.1; rw [hcj] at h; exact h
      have hbond : ∀ y : Fin 4 → ℤ, (c.val.2.1 : Tor (ellT S.L S.mT)) = shiftPt n k j y → (∀ i, |(y i : ℝ) - 1 / 2| ≤ 4 * ngR S n j) →
          (∀ i, |((y + ev c.val.2.2) i : ℝ) - 1 / 2| ≤ 4 * ngR S n j) → False := fun y hy h1 h2 => by
        refine hc ⟨(y, c.val.2.2), fun i => ?_, fun i => ?_⟩ ?_
        · simpa [lpt_apply, nq_apply] using h1 i
        · simpa [lpt_apply, nq_apply] using h2 i
        · exact Subtype.ext (Prod.ext hcj.symm (Prod.ext hy.symm rfl))
      have hev : ∀ (y : Fin 4 → ℤ) (μ i : Fin 4), |((y + ev μ) i : ℝ) - (y i : ℝ)| ≤ 1 := fun y μ i => by
        simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_left, ev]
        by_cases h : i = μ
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      constructor
      · intro hin
        obtain ⟨y, hy, hb⟩ := near_lattice k hjn hj hℓ hpt hin
        refine hbond y hy (fun i => by linarith [hb i]) fun i => ?_
        have h1 := hev y c.val.2.2 i
        have h2 := abs_sub_le (((y + ev c.val.2.2) i : ℝ)) ((y i : ℝ)) (1 / 2)
        linarith [hb i]
      · intro hin
        have hin' : npt S n k j (c.val.2.1 + step (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) j c.val.2.2) ∈
            RetainedNear.cube nq (3 * ngR S n j) := by
          have := hin; rw [hcj] at this; exact this
        have hmem : c.val.2.1 + step (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) j c.val.2.2 ∈ S.TL j :=
          fun ν => latC_add (hpt ν) (step_mem_TL (S := S) j _ ν)
        obtain ⟨y', hy', hb'⟩ := near_lattice k hjn hj hℓ hmem hin'
        have hy : (c.val.2.1 : Tor (ellT S.L S.mT)) = shiftPt n k j (y' - ev c.val.2.2) := by
          have e := shiftPt_step (j := j) k (y' - ev c.val.2.2) c.val.2.2
          rw [sub_add_cancel] at e
          exact (add_right_cancel (e.trans hy'.symm)).symm
        refine hbond (y' - ev c.val.2.2) hy (fun i => ?_) fun i => ?_
        · have h1 := hev (y' - ev c.val.2.2) c.val.2.2 i
          rw [sub_add_cancel, abs_sub_comm] at h1
          have h2 := abs_sub_le (((y' - ev c.val.2.2) i : ℝ)) ((y' i : ℝ)) (1 / 2)
          linarith [hb' i]
        · rw [sub_add_cancel]; linarith [hb' i]
  inside c := ⟨npt_mem_cube8 k hℓ _, npt_mem_cube8 k hℓ _⟩

end RetainedSmallField
end CoreLean

end
