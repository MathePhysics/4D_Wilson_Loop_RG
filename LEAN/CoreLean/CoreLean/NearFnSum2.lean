module

public import CoreLean.NearFnSum

@[expose] public section

/-! # The sums `eq:near-cancellation-sum` for the action terms, and the second sum

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`(b): "The action terms contribute at most
`CM^{10}E₀Σ_ze^{−δ|z−x|_∞/64} ⩽ CM^{14}E₀`. The domains with `diam X ⩾ R` have `d_j(X) ⩾ R/(2M) − 2 = 1/(2h) − 2`, so that the
factor `e^{−d_j(X)}`, split off from `e^{−(κ−2)d_j(X)}`, gives the second sum with the factor `e^{2−1/(2h)}`; the action
terms have `diam X_z = 2 < R`."

With the points of the graph the diameter bound is `7M(d + 2)`, so the domains with `diam ⩾ R` have
`d_j(X) ⩾ R/(7M) − 2`, and the factor is `e^{2 − R/(7M)}`, `R/M = 1/h` (`nf_sum2_pairs`). The sets of the action terms
have the diameter at most `42` (`diam_npt_actSet`), and the sum over `𝒵_□` is bounded by `npt_lattice_sum`
(`nf_sum_actions`).
* `actSet_near`, `diam_npt_actSet`, `nf_sum_actions`, `nf_sum2_pairs`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete StepCubes RetainedNear
  RetainedGauge MultiscaleAverages BlockFormDirichlet.LayerBump

variable {S : SeqDom} {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}

/-- The points of `actSet S j z`, `z ∈ 𝒵_□`, are within `(7/2)Ra_j` of `y_□` for `R ⩾ 6`. -/
lemma actSet_near (hn : n ≤ S.k) (hjn : j ≤ n) (hR6 : 6 ≤ ngR S n j) {z : Site (SequenceAverages.N0 S)}
    (hz : z ∈ zBox S n k j) : ∀ p ∈ actSet S j z, ‖p - cornerPt S n k‖ ≤ 7 / 2 * ngR S n j * sp S.L S.k j := by
  classical
  intro p hp
  have ha := sp_pos' (S := S) j
  unfold zBox at hz
  rw [Finset.mem_filter] at hz
  have hz2 := hz.2.2 z (by rw [hBase_self]; exact one_ne_zero)
  have h2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 2
  rw [h2, mem_cell] at hz2
  push_cast at hz2
  rw [stepSide_eq_ngR S hjn] at hz2
  have ha0 := eta_pos (k := S.k) S.Lpos
  have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
  have hp' : ‖p - S.ef z‖ ≤ ((S.L : ℝ) ^ j + 2) * a0 S := (pi_norm_le_iff_of_nonneg (by positivity)).2 hp
  have h3 : ((S.L : ℝ) ^ j + 2) * a0 S ≤ 3 * sp S.L S.k j := by rw [hsp]; nlinarith
  have htri : ‖p - cornerPt S n k‖ ≤ ‖p - S.ef z‖ + ‖S.ef z - cornerPt S n k‖ := by
    have e : p - cornerPt S n k = (p - S.ef z) + (S.ef z - cornerPt S n k) := by abel
    rw [e]; exact norm_add_le _ _
  nlinarith

/-- **The diameter of the points of `actSet S j z` is at most `42`.** -/
lemma diam_npt_actSet (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) (hn : n ≤ S.k) (hjn : j ≤ n)
    (hR6 : 6 ≤ ngR S n j) {z : Site (SequenceAverages.N0 S)} (hz : z ∈ zBox S n k j) :
    diam (npt S n k j '' actSet S j z) ≤ 42 := by
  have ha := sp_pos' (S := S) j
  have ha0 := eta_pos (k := S.k) S.Lpos
  have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
  refine (diam_npt_le k hℓ (actSet_near k hn hjn hR6 hz) (D := 6 * sp S.L S.k j) (by positivity)
    fun w hw w' hw' => ?_).trans (le_of_eq (by field_simp; norm_num))
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
  have e : (w - w') ν = (w - S.ef z) ν - (w' - S.ef z) ν := by simp
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := hw ν
  have := hw' ν
  rw [hsp]; nlinarith

/-- **The sum over the action terms.** -/
theorem nf_sum_actions (hn : n ≤ S.k) (hjn : j ≤ n) (hj : j ≤ S.k)
    (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) (hR6 : 6 ≤ ngR S n j)
    {x : P} (hx : x ∈ RetainedNear.cube nq (4 * ngR S n j)) {Φz δ : ℝ} (hΦz : 0 ≤ Φz) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 512) :
    ∑ z ∈ zBox S n k j, Φz * (2 + diam (npt S n k j '' actSet S j z)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' actSet S j z) / 64) ≤
      Φz * 44 ^ 16 * Real.exp 1 * (2 / (1 - Real.exp (-(δ / 64 / 4)))) ^ 4 := by
  classical
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  obtain ⟨y, hxy, hy⟩ := round_near hx
  set p₀ := shiftPt n k j y with hp₀
  have hp₀T : p₀ ∈ S.TL j := shiftPt_mem k hjn y
  have hp₀d : ‖p₀ - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j :=
    (shiftPt_dist k j hy).trans (by nlinarith)
  have hnp₀ : npt S n k j p₀ = lpt y := npt_shift k hℓ fun ν => (hy ν).trans (by linarith)
  have hzin : ∀ z : Site (SequenceAverages.N0 S), S.ef z ∈ actSet S j z := fun z μ => by
    rw [sub_self, Pi.zero_apply, norm_zero]
    have := eta_pos (k := S.k) S.Lpos
    positivity
  -- the bound of each term
  have hterm : ∀ z ∈ zBox S n k j, Φz * (2 + diam (npt S n k j '' actSet S j z)) ^ 16 *
      Real.exp (-δ * infDist x (npt S n k j '' actSet S j z) / 64) ≤
      Φz * 44 ^ 16 * Real.exp 1 * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j (S.ef z)))) :=
    fun z hz => by
      have hdiam := diam_npt_actSet k hℓ hn hjn hR6 hz
      have hbdd : Bornology.IsBounded (npt S n k j '' actSet S j z) :=
        (cube_bounded (8 * ngR S n j)).subset (by rintro _ ⟨w, -, rfl⟩; exact npt_mem_cube8 k hℓ w)
      have hI := infDist_ge_sub_diam (a := x) (mem_image_of_mem (npt S n k j) (hzin z)) hbdd
      have htri := dist_triangle (npt S n k j p₀) x (npt S n k j (S.ef z))
      have hxy' : dist (npt S n k j p₀) x ≤ 1 := by rw [hnp₀, dist_comm]; exact hxy
      have hd0 := diam_nonneg (s := npt S n k j '' actSet S j z)
      have hpow : (2 + diam (npt S n k j '' actSet S j z)) ^ 16 ≤ 44 ^ 16 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 16
      have hexp : Real.exp (-δ * infDist x (npt S n k j '' actSet S j z) / 64) ≤
          Real.exp 1 * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j (S.ef z)))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      calc Φz * (2 + diam (npt S n k j '' actSet S j z)) ^ 16 *
            Real.exp (-δ * infDist x (npt S n k j '' actSet S j z) / 64)
          ≤ Φz * 44 ^ 16 * (Real.exp 1 * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j (S.ef z))))) := by
            gcongr
        _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  -- the sum over the points
  have hinj : Set.InjOn S.ef (zBox S n k j : Set (Site (SequenceAverages.N0 S))) := fun a _ b _ h =>
    emb_injective S.Lpos (N0_eq S) h
  rw [← Finset.sum_image (f := fun w => Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j w)))) hinj]
  have hFT : ∀ w ∈ (zBox S n k j).image S.ef, w ∈ S.TL j := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    unfold zBox at hz
    rw [Finset.mem_filter] at hz
    exact (inLat_iff S.Lpos (N0_eq S) z).1 hz.2.1
  have hF7 : ∀ w ∈ (zBox S n k j).image S.ef, ‖w - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact (actSet_near k hn hjn hR6 hz _ (hzin z)).trans (by nlinarith)
  have hlat := npt_lattice_sum k hj hℓ hp₀T hp₀d _ hFT hF7 (c := δ / 64) (by positivity)
  have hK : 0 ≤ Φz * 44 ^ 16 * Real.exp 1 := by positivity
  exact mul_le_mul_of_nonneg_left hlat hK

/-- **The second sum over the pairs**: the domains with the diameter at least `R`. -/
theorem nf_sum2_pairs (hn : n ≤ S.k) (hjn : j ≤ n) (hj : j ≤ S.k) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    {x : P} (hx : x ∈ RetainedNear.cube nq (4 * ngR S n j)) {E₀ κ δ : ℝ} (hE₀ : 0 ≤ E₀)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ) (hδ : 0 < δ) (hδM : δ * (S.L : ℝ) ^ S.mM ≤ 1 / 512) :
    ∑ p ∈ (nfPairs S hj n k).filter (fun p => ngR S n j ≤ diam (npt S n k j '' p.1)),
        E₀ * Real.exp (-κ * linearSize S j p.1) * (2 + diam (npt S n k j '' p.1)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64) ≤
      Real.exp (2 - ngR S n j / (7 * (S.L : ℝ) ^ S.mM)) *
        (E₀ * (9 * (S.L : ℝ) ^ S.mM) ^ 16 * (16 ! : ℝ) * Real.exp 5 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
          (2 / (1 - Real.exp (-(δ / 64 / 4)))) ^ 4) := by
  classical
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by have := S.Lpos; positivity
  set c := Real.exp (2 - ngR S n j / (7 * (S.L : ℝ) ^ S.mM)) with hc
  have hterm : ∀ p ∈ (nfPairs S hj n k).filter (fun p => ngR S n j ≤ diam (npt S n k j '' p.1)),
      E₀ * Real.exp (-κ * linearSize S j p.1) * (2 + diam (npt S n k j '' p.1)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64) ≤
      c * (E₀ * Real.exp (-(κ - 1) * linearSize S j p.1) * (2 + diam (npt S n k j '' p.1)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64)) := fun p hp => by
    rw [Finset.mem_filter, mem_nfPairs] at hp
    obtain ⟨⟨⟨hXl, hX2⟩, -, -⟩, hRd⟩ := hp
    have hdiam := diam_npt_domain k hn hjn hj hℓ hXl hX2
    have hd : ngR S n j / (7 * (S.L : ℝ) ^ S.mM) - 2 ≤ linearSize S j p.1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
    have he : Real.exp (-κ * linearSize S j p.1) ≤ c * Real.exp (-(κ - 1) * linearSize S j p.1) := by
      rw [hc, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hrest : 0 ≤ (2 + diam (npt S n k j '' p.1)) ^ 16 * Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64) := by
      have := diam_nonneg (s := npt S n k j '' p.1); positivity
    calc E₀ * Real.exp (-κ * linearSize S j p.1) * (2 + diam (npt S n k j '' p.1)) ^ 16 *
          Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64)
        = E₀ * Real.exp (-κ * linearSize S j p.1) * ((2 + diam (npt S n k j '' p.1)) ^ 16 *
          Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64)) := by ring
      _ ≤ E₀ * (c * Real.exp (-(κ - 1) * linearSize S j p.1)) * ((2 + diam (npt S n k j '' p.1)) ^ 16 *
          Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64)) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_left ?_ hc0
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => ?_).trans
    (nf_sum_pairs k hn hjn hj hℓ hx hE₀ (by linarith) hδ hδM)
  have := diam_nonneg (s := npt S n k j '' p.1); positivity

end RetainedSmallField
end CoreLean

end
