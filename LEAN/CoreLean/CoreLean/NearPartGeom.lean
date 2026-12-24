module

public import CoreLean.NearPartData
public import CoreLean.NearFunctionTermsIV
public import CoreLean.LocalUnitsCubeGeom
public import CoreLean.BlockFormBumpAverage

@[expose] public section

/-! # `lem:near-part-space`: the bonds near the sets of the terms

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`: "For a term of `Φ_□` with the set `X ⊂ □^{∼2}`, or
`X_z ⊂ □^{∼2}` for an action term, the bonds with an end within `½Ma_n` of the set are bonds of `Q`", and "the
directions `δB_o` and `B_o` are supported at the distance at least `R − 1` from the set of each term".

* `qbond_of_close`: a layer bond whose first end is within `(4R − 1)a_j` of `y_□` is a bond of `Q`: the layers below
  `j` have their first ends outside `□^{∼4}`, and a site of `T^{(j)}` is `y₀ + a_jy` with integer `y`;
* `nfXt_close`: the sets of the terms lie within `(3R + 3)a_j` of `y_□` (the action sets `X_z` are the cubes of the
  side `2(L^j + 2)a₀` about sites of `□^{∼2}`);
* `nearBonds_Q`: the bonds within `½Ma_n` of the set of a term are bonds of `Q` (`R ⩾ 8`);
* `supportDist_far`: a function on the bonds which vanishes at the bonds of `Q` has its support at the distance at
  least `R − 4` (in the unit `a_j`) from the set of each term, and so `e^{−δ supportDist}‖u‖ ⩽ e^{−δ(R−4)}‖u‖`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

/-- The first end of a layer bond of the minimal sequence of `□₀`, as a point of the torus of `S`. -/
def fstPt {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k}
    (c : LBond (zoneT S Q (cube0 S n k) j hj)) : Tor (ellT S.L S.mT) := c.val.2.1

omit [NeZero N] in
lemma norm_sub_le_dist_add {E : Type*} [SeminormedAddCommGroup E] (a x p : E) : ‖a - p‖ ≤ dist a x + ‖x - p‖ := by
  rw [dist_eq_norm]
  have e : a - p = (a - x) + (x - p) := by abel
  rw [e]; exact norm_add_le _ _

/-- **A layer bond whose first end is within `(4R − 1)a_j` of `y_□` is a bond of `Q`.** -/
theorem qbond_of_close (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (c : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)))
    (hc : ‖fstPt c - cornerPt S n k‖ ≤ (4 * ngR S n j - 1) * sp S.L S.k j) :
    ∃ b, nBond Q hnk k hjn hM b = c := by
  have hj := hjn.trans hnk
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hstep := stepSide_eq_ngR S hjn
  -- the scale of the bond is at most `j`
  have hle : c.val.1 ≤ j := by
    by_contra hgt
    rcases c.2.2.2.1 with h | h
    · have h' : c.val.2.1 ∈ (if c.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) c.val.1 else ∅) := h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h'; exact h'
    · have h' : _ ∈ (if c.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) c.val.1 else ∅) := h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h'; exact h'
  rcases lt_or_eq_of_le hle with hlt | hcj
  · -- a lower layer: the first end is outside `□^{∼4}`
    exfalso
    have hx := c.2.2.2.2.1
    have hx' : c.val.2.1 ∉ minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (c.val.1 + 1) := by
      have h' : c.val.2.1 ∉ (if c.val.1 + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (c.val.1 + 1)
        else ∅) := hx
      rwa [ite_eq_left_of_eq_true _ _ (eq_true (by omega))] at h'
    have h5 := cube4_ball_not hnk k fun h4 => hx' (minimalDomain_anti S Q.P.m₁ Q.mc (cube0 S n k)
      (by omega : c.val.1 + 1 ≤ n + 1) (cube4_subset_top S hnk k Q.m₁_le hM h4))
    rw [hstep] at h5
    have h5' : 5 * (ngR S n j * sp S.L S.k j) < ‖fstPt c - cornerPt S n k‖ := h5
    nlinarith
  · -- the layer `j`: the first end is `y₀ + a_jy` with `|y − q|_∞ ⩽ 4R − 1`
    have hpt : fstPt c ∈ S.TL j := by
      have h := c.2.2.1; rw [hcj] at h; exact h
    have hw7 : ‖fstPt c - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j := hc.trans (by nlinarith)
    choose m hm using ncoord_int k hjn hj hpt
    have hy : fstPt c = shiftPt n k j m := funext fun i => by
      rw [coe_ncoord n k j (fstPt c) i, hm i]; rfl
    have hb : ∀ i, |(m i : ℝ) - 1 / 2| ≤ 4 * ngR S n j - 1 := fun i => by
      rw [← hm i]
      have e := abs_ncoord k hℓ hw7 i
      have h2 : ‖(fstPt c - cornerPt S n k) i‖ ≤ (4 * ngR S n j - 1) * sp S.L S.k j :=
        (norm_le_pi_norm _ i).trans hc
      have : |ncoord S n k j (fstPt c) i - 1 / 2| * sp S.L S.k j ≤ (4 * ngR S n j - 1) * sp S.L S.k j := by linarith
      exact le_of_mul_le_mul_right this ha
    have hev : ∀ i, |((m + ev c.val.2.2) i : ℝ) - 1 / 2| ≤ 4 * ngR S n j := fun i => by
      have h1 : |((m + ev c.val.2.2) i : ℝ) - (m i : ℝ)| ≤ 1 := by
        simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_left, ev]
        by_cases h : i = c.val.2.2
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      have h2 := abs_sub_le (((m + ev c.val.2.2) i : ℝ)) ((m i : ℝ)) (1 / 2)
      linarith [hb i]
    refine ⟨⟨(m, c.val.2.2), fun i => ?_, fun i => ?_⟩, ?_⟩
    · have := hb i; simp only [lpt_apply, nq_apply]; linarith
    · simpa [lpt_apply, nq_apply] using hev i
    · exact Subtype.ext (Prod.ext hcj.symm (Prod.ext hy.symm rfl))

open Classical in
/-- **The sets of the terms lie within `(3R + 3)a_j` of `y_□`.** -/
theorem nfXt_close {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (i : NFIdx S (hjn.trans hnk) n k) : ∀ p ∈ nfXt S i, ‖p - cornerPt S n k‖ ≤ (3 * ngR S n j + 3) * sp S.L S.k j := by
  have ha0 := eta_pos (k := S.k) S.Lpos
  have hstep := stepSide_eq_ngR S hjn
  have h2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hnk k 2
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
  · intro w hw
    rw [mem_nfPairs] at hp
    have hw2 := hp.1.2 hw
    rw [h2, mem_cell] at hw2
    push_cast at hw2
    have := sp_pos' (S := S) j
    rw [hstep] at hw2
    linarith
  · intro w hw
    unfold zBox at hz
    rw [Finset.mem_filter] at hz
    have hz2 := hz.2.2 z (by rw [hBase_self]; exact one_ne_zero)
    rw [h2, mem_cell] at hz2
    push_cast at hz2
    have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hp' : ‖w - S.ef z‖ ≤ ((S.L : ℝ) ^ j + 2) * a0 S :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 hw
    have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
    have hj3 : ((S.L : ℝ) ^ j + 2) * a0 S ≤ 3 * sp S.L S.k j := by rw [hsp]; nlinarith
    have htri : ‖w - cornerPt S n k‖ ≤ ‖w - S.ef z‖ + ‖S.ef z - cornerPt S n k‖ := by
      have e : w - cornerPt S n k = (w - S.ef z) + (S.ef z - cornerPt S n k) := by abel
      rw [e]; exact norm_add_le _ _
    rw [hstep] at hz2
    linarith

/-- **The bonds within `½Ma_n` of the set of a term are bonds of `Q`.** -/
theorem nearBonds_Q (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (i : NFIdx S (hjn.trans hnk) n k) :
    ∀ c ∈ nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i) (gridSide S (S.L ^ S.mM) n / 2),
      ∃ b, nBond Q hnk k hjn hM b = c := by
  rintro c ⟨x, hx, hd⟩
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_54 Q n j hM
  have hg : gridSide S (S.L ^ S.mM) n = ngR S n j * sp S.L S.k j := by
    rw [← stepSide_eq_ngR S hjn]; unfold gridSide stepSide; push_cast; ring
  refine qbond_of_close Q hnk k hjn hM hℓ c ?_
  have h1 := nfXt_close hnk k hjn i x hx
  have htri := norm_sub_le_dist_add (fstPt c) x (cornerPt S n k)
  have hd' : dist (fstPt c) x ≤ ngR S n j * sp S.L S.k j / 2 := by rw [← hg]; exact hd
  nlinarith

/-- A function which vanishes at the bonds of `Q` and does not vanish at `c`: the first end of `c` is at the distance
more than `(R − 4)a_j` from the set of each term. -/
theorem far_of_notQ (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (i : NFIdx S (hjn.trans hnk) n k) (c : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)))
    (hc : ∀ b, nBond Q hnk k hjn hM b ≠ c) (p : Tor (ellT S.L S.mT)) (hp : p ∈ nfXt S i) :
    (ngR S n j - 4) * sp S.L S.k j < dist p (fstPt c) := by
  have ha := sp_pos' (S := S) j
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := qbond_of_close Q hnk k hjn hM hℓ c (by
    have h1 := nfXt_close hnk k hjn i p hp
    have htri := norm_sub_le_dist_add (fstPt c) p (cornerPt S n k)
    rw [dist_comm] at htri
    nlinarith)
  exact hc b hb

/-- **The decay factor of a direction which vanishes at the bonds of `Q`.** -/
theorem supportDist_far {V : Type*} [NormedAddCommGroup V] (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) (i : NFIdx S (hjn.trans hnk) n k)
    (u : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → V) (hu : ∀ b, u (nBond Q hnk k hjn hM b) = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-δ * supportDist (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i) j u) * ‖u‖ ≤
      Real.exp (-δ * (ngR S n j - 4)) * ‖u‖ := by
  by_cases h0 : u = 0
  · subst h0; simp
  obtain ⟨c, hc⟩ : ∃ c, u c ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  -- a fine site of the set of the term
  obtain ⟨x₀, hx₀⟩ : ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ nfXt S i := by
    rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
    · rw [mem_nfPairs] at hp
      exact ⟨crd S 0 p.2, by
        show S.ef (crd S 0 p.2) ∈ p.1
        rw [LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S hp.2.1)]; exact hp.2.2⟩
    · refine ⟨z, fun μ => ?_⟩
      simp only [sub_self, Pi.zero_apply, norm_zero]
      have := eta_pos (k := S.k) S.Lpos
      have : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
      show (0 : ℝ) ≤ ((S.L : ℝ) ^ j + 2) * a0 S
      positivity
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hD : ngR S n j - 4 ≤ supportDist (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i) j u := by
    refine le_csInf ⟨_, ⟨(x₀, c), ⟨hx₀, hc⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, c'⟩, ⟨hx, hc'⟩, rfl⟩
    have hnQ : ∀ b, nBond Q hnk k hjn hM b ≠ c' := fun b hb => hc' (hb ▸ hu b)
    have hfar := far_of_notQ Q hnk k hjn hM hℓ i c' hnQ _ hx
    have hdist := WalkFamilies.dist_ef_le_dinf (S := zoneT S Q (cube0 S n k) j (hjn.trans hnk)) x
      (LayerBump.initialFine _ c')
    rw [LayerBump.ef_initialFine] at hdist
    show ngR S n j - 4 ≤ (Blocks.dinf x (LayerBump.initialFine _ c') : ℝ) / (S.L : ℝ) ^ j
    rw [le_div_iff₀ hLj]
    have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * eta S.L S.k := rfl
    have he := eta_pos (k := S.k) S.Lpos
    have h1 : (ngR S n j - 4) * ((S.L : ℝ) ^ j * eta S.L S.k) <
        (Blocks.dinf x (LayerBump.initialFine _ c') : ℝ) * eta S.L S.k := by
      rw [← hsp]; exact hfar.trans_eq hdist
    nlinarith
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)

end RetainedSmallField
end CoreLean

end
