module

public import CoreLean.NearFunctionDef
public import CoreLean.NearSumGeom

@[expose] public section

/-! # The sums `eq:near-cancellation-sum` for the terms of the domains

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`(b): "a domain `X` has at most `(M + 1)⁴#(X)` points `z`
and `diam X ⩽ M(2d_j(X) + 4)`, … `Σ_{z∈X}Φ⁰_{(X,z)}(2 + diam X)^{16} ⩽ CM^{20}E₀e^{−(κ−2)d_j(X)}`. We assign to `X` a cube
`□_X` … with `eq:domain-sum`, valid because `κ − 3 ⩾ 2^9(6log2 + 1)`, the sum over the `X` is at most
`CM^{20}E₀Σ_{□'}e^{−δdist(x,□')/64}`".

We sum over the pairs `(X, z)` directly. For a point `x` of `Q` let `p₀` be the site of the nearest integer point. By the
diameter bound `diam ⩽ 7M(d + 2)`, `δM ⩽ 1/512`, and `(d + 2)^{16} ⩽ 16!e^{d+2}`, the term of `(X, z)` is at most
`E₀(9M)^{16}16!e^5e^{−(κ'−2)d_j(X)}e^{−(δ/64)|npt(p₀) − npt(z)|}` (`pair_term_le`); the sum over the domains through `z`
is at most `2^8(2^{6·2^{10}} + 1)` (`domain_sum_point`), and the sum over `z` at most `(2/(1 − e^{−δ/256}))⁴`
(`npt_lattice_sum`): `nf_sum_pairs`.
* `pow16_le`, `pair_term_le`, `nf_sum_pairs`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete StepCubes RetainedNear
  RetainedGauge MultiscaleAverages BlockFormDirichlet.LayerBump

lemma pow16_le {t : ℝ} (ht : 0 ≤ t) : t ^ 16 ≤ (16 ! : ℝ) * Real.exp t := by
  have h := Real.pow_div_factorial_le_exp t ht 16
  have hf : (0 : ℝ) < (16 ! : ℝ) := by exact_mod_cast Nat.factorial_pos 16
  rw [div_le_iff₀ hf] at h
  linarith

/-- **The bound of one term.** -/
lemma pair_term_le {E₀ κ' δ M d D A : ℝ} (hE₀ : 0 ≤ E₀) (hM : 1 ≤ M) (hd : 0 ≤ d) (hδ : 0 < δ) (hδM : δ * M ≤ 1 / 512)
    (hdiam0 : 0 ≤ A) (hdiam : A ≤ 7 * (M * (d + 2))) {I : ℝ} (hI : D - 1 - A ≤ I) :
    E₀ * Real.exp (-κ' * d) * (2 + A) ^ 16 * Real.exp (-δ * I / 64) ≤
      E₀ * (9 * M) ^ 16 * (16 ! : ℝ) * Real.exp 5 * Real.exp (-(κ' - 2) * d) * Real.exp (-(δ / 64 * D)) := by
  have hA : 2 + A ≤ 9 * M * (d + 2) := by nlinarith
  have hpow : (2 + A) ^ 16 ≤ (9 * M) ^ 16 * ((16 ! : ℝ) * Real.exp (d + 2)) := by
    calc (2 + A) ^ 16 ≤ (9 * M * (d + 2)) ^ 16 := pow_le_pow_left₀ (by linarith) hA 16
      _ = (9 * M) ^ 16 * (d + 2) ^ 16 := by ring
      _ ≤ (9 * M) ^ 16 * ((16 ! : ℝ) * Real.exp (d + 2)) := by
          gcongr; exact pow16_le (by linarith)
  have hexp : Real.exp (-δ * I / 64) ≤ Real.exp (d + 1) * Real.exp (-(δ / 64 * D)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : δ * (1 + A) ≤ 64 * (d + 1) := by nlinarith
    nlinarith
  have hcomb : Real.exp (-κ' * d) * Real.exp (d + 2) * Real.exp (d + 1) ≤
      Real.exp 5 * Real.exp (-(κ' - 2) * d) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hf : (0 : ℝ) ≤ (16 ! : ℝ) := by positivity
  calc E₀ * Real.exp (-κ' * d) * (2 + A) ^ 16 * Real.exp (-δ * I / 64)
      ≤ E₀ * Real.exp (-κ' * d) * ((9 * M) ^ 16 * ((16 ! : ℝ) * Real.exp (d + 2))) *
          (Real.exp (d + 1) * Real.exp (-(δ / 64 * D))) := by gcongr
    _ = E₀ * (9 * M) ^ 16 * (16 ! : ℝ) * (Real.exp (-κ' * d) * Real.exp (d + 2) * Real.exp (d + 1)) *
          Real.exp (-(δ / 64 * D)) := by ring
    _ ≤ E₀ * (9 * M) ^ 16 * (16 ! : ℝ) * (Real.exp 5 * Real.exp (-(κ' - 2) * d)) * Real.exp (-(δ / 64 * D)) := by
        gcongr
    _ = _ := by ring

variable {S : SeqDom} {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}

/-- **The sum over the pairs** (see the module documentation). -/
theorem nf_sum_pairs (hn : n ≤ S.k) (hjn : j ≤ n) (hj : j ≤ S.k) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    {x : P} (hx : x ∈ RetainedNear.cube nq (4 * ngR S n j)) {E₀ κ' δ : ℝ} (hE₀ : 0 ≤ E₀)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ') (hδ : 0 < δ) (hδM : δ * (S.L : ℝ) ^ S.mM ≤ 1 / 512) :
    ∑ p ∈ nfPairs S hj n k, E₀ * Real.exp (-κ' * linearSize S j p.1) * (2 + diam (npt S n k j '' p.1)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64) ≤
      E₀ * (9 * (S.L : ℝ) ^ S.mM) ^ 16 * (16 ! : ℝ) * Real.exp 5 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
        (2 / (1 - Real.exp (-(δ / 64 / 4)))) ^ 4 := by
  classical
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  set M : ℝ := (S.L : ℝ) ^ S.mM with hMdef
  set K := E₀ * (9 * M) ^ 16 * (16 ! : ℝ) * Real.exp 5 with hK
  have hK0 : 0 ≤ K := by positivity
  -- the site of the nearest integer point
  obtain ⟨y, hxy, hy⟩ := round_near hx
  set p₀ := shiftPt n k j y with hp₀
  have hp₀T : p₀ ∈ S.TL j := shiftPt_mem k hjn y
  have hp₀d : ‖p₀ - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j :=
    (shiftPt_dist k j hy).trans (by nlinarith)
  have hnp₀ : npt S n k j p₀ = lpt y := npt_shift k hℓ fun ν => (hy ν).trans (by linarith)
  have hc2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hn k 2
  have hnear : ∀ w ∈ cube2 S n k, ‖w - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j := fun w hw => by
    rw [hc2, mem_cell] at hw
    push_cast at hw
    rw [stepSide_eq_ngR S hjn] at hw
    nlinarith
  -- the bound of each term
  have hterm : ∀ p ∈ nfPairs S hj n k, E₀ * Real.exp (-κ' * linearSize S j p.1) *
      (2 + diam (npt S n k j '' p.1)) ^ 16 * Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64) ≤
      K * Real.exp (-(κ' - 2) * linearSize S j p.1) *
        Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j p.2))) := fun p hp => by
    rw [mem_nfPairs] at hp
    obtain ⟨⟨hXl, hX2⟩, hzT, hzX⟩ := hp
    have hd0 : 0 ≤ linearSize S j p.1 := by
      rw [linearSize_eq_size S hj]; exact size_nonneg (gridSide_pos S S.mM j) _
    have hdiam := diam_npt_domain k hn hjn hj hℓ hXl hX2
    have hbdd : Bornology.IsBounded (npt S n k j '' p.1) :=
      (cube_bounded (8 * ngR S n j)).subset (by rintro _ ⟨w, -, rfl⟩; exact npt_mem_cube8 k hℓ w)
    have hI := infDist_ge_sub_diam (a := x) (mem_image_of_mem (npt S n k j) hzX) hbdd
    have htri := dist_triangle (npt S n k j p₀) x (npt S n k j p.2)
    have hxy' : dist (npt S n k j p₀) x ≤ 1 := by rw [hnp₀, dist_comm]; exact hxy
    have h1 : dist (npt S n k j p₀) (npt S n k j p.2) - 1 - diam (npt S n k j '' p.1) ≤
        infDist x (npt S n k j '' p.1) := by linarith
    have := pair_term_le (κ' := κ') hE₀ hM1 hd0 hδ hδM diam_nonneg hdiam h1
    rw [hK]; exact this
  refine (Finset.sum_le_sum hterm).trans ?_
  -- the sum over the fibres of `z`
  set Fz := (nfPairs S hj n k).image Prod.snd with hFz
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Fz) fun p hp => Finset.mem_image_of_mem _ hp]
  have hfib : ∀ z ∈ Fz, ∑ p ∈ (nfPairs S hj n k).filter (fun p => p.2 = z),
      K * Real.exp (-(κ' - 2) * linearSize S j p.1) * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j p.2))) ≤
      K * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j z))) :=
    fun z _ => by
      have e : ∀ p ∈ (nfPairs S hj n k).filter (fun p => p.2 = z),
          K * Real.exp (-(κ' - 2) * linearSize S j p.1) *
            Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j p.2))) =
          K * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j z))) *
            Real.exp (-(κ' - 2) * linearSize S j p.1) := fun p hp => by
        rw [(Finset.mem_filter.1 hp).2]; ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
      have hinj : Set.InjOn Prod.fst (((nfPairs S hj n k).filter (fun p => p.2 = z) : Finset _) :
          Set (Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT))) := fun p hp p' hp' h => by
        have hp1 := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
        have hp2 := Finset.mem_filter.1 (Finset.mem_coe.1 hp')
        exact Prod.ext h (hp1.2.trans hp2.2.symm)
      rw [← Finset.sum_image (f := fun X => Real.exp (-(κ' - 2) * linearSize S j X)) hinj]
      have hsub : ((nfPairs S hj n k).filter (fun p => p.2 = z)).image Prod.fst ⊆ polDomains S hj z := by
        intro X hX
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hX
        rw [Finset.mem_filter, mem_nfPairs] at hp
        rw [mem_polDomains]
        exact ⟨hp.1.1.1, hp.2 ▸ hp.1.2.2⟩
      have hκ' : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ' - 2 := by linarith
      have hds := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans
        (domain_sum_point S hj hκ' z)
      have hE : 0 ≤ K * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j z))) := by positivity
      calc K * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j z))) *
            ∑ X ∈ ((nfPairs S hj n k).filter (fun p => p.2 = z)).image Prod.fst,
              Real.exp (-(κ' - 2) * linearSize S j X)
          ≤ K * Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j z))) *
              (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) := mul_le_mul_of_nonneg_left hds hE
        _ = _ := mul_right_comm _ _ _
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have hFzT : ∀ z ∈ Fz, z ∈ S.TL j := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    exact ((mem_nfPairs S hj n k p).1 hp).2.1
  have hFz7 : ∀ z ∈ Fz, ‖z - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    have hp' := (mem_nfPairs S hj n k p).1 hp
    exact hnear _ (hp'.1.2 hp'.2.2)
  have hlat := npt_lattice_sum k hj hℓ hp₀T hp₀d Fz hFzT hFz7 (c := δ / 64) (by positivity)
  have hKB : 0 ≤ K * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) := by positivity
  calc K * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
        ∑ z ∈ Fz, Real.exp (-(δ / 64 * dist (npt S n k j p₀) (npt S n k j z)))
      ≤ K * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * (2 / (1 - Real.exp (-(δ / 64 / 4)))) ^ 4 :=
        mul_le_mul_of_nonneg_left hlat hKB
    _ = _ := by rw [hK]

end RetainedSmallField
end CoreLean

end
