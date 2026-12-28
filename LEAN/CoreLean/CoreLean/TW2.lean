module

public import CoreLean.WalkIsWide
public import CoreLean.WalkW1Bound
public import CoreLean.TW1

@[expose] public section

/-! # `lem:transposed-walks`: the Laplacian of a walk term at an admissible quadruple

BALABAN_CORE.tex, proof of `lem:transposed-walks`(i) (l. 10113–10140). As in `walk_fieldNorm_bound`: the first factor is
bounded at the frame of its cube (`lap_first_local`, the Laplacian of `F_□u` of `eq:transposed-factors`), the others by
the chain at the rate `3/8 δ_sf` (`chain_rate`), and a walk of length `0` reads its input on the blocks of its cube
(`sum_cubeRestrict`).
* `walk_lap_bound`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- **The Laplacian of a walk term of `G′` at an admissible quadruple.** -/
theorem walk_lap_bound (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R : SeqDom) {C₁ C₂ C_w : ℝ}
    (hC₁ : 0 ≤ C₁) (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hC_w : 0 < C_w) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a : ℝ, 0 < a ∧
      ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 3 ≤ S.mM → 2 ≤ e → m₀ ≤ m' →
        21 * R.L ≤ S.L ^ (e - m') → 10 * S.L ^ S.mM < S.L ^ S.mT →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        S.toContSeq.r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {c : ℝ}, (∀ x : Bp S, ∑ z : Bp S, Real.exp (-(3 / 8 * dsf0 S / 2 * S.dF x.1 z.1)) ≤ c) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (cw : ℝ), 0 < cw →
          864 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ 1 → 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ a →
        ∀ {B : ℝ}, 0 ≤ B →
          let α' := 18 * (S.L : ℝ) ^ 2 * (0 + 27 * (S.L : ℝ) ^ 4 * (2 * cw))
          Cw S N (dsf0 S) α' C₁ C₂ ≤ B →
          Cw S N (dsf0 S) α' C₁ C₂ * S.toContSeq.c1 (7 / 16) (dsf0 S) ≤ C_w →
          Cw S N (dsf0 S) α' C₁ C₂ * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w →
          bSE S S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤ C_w →
        ∀ (RW : ℕ) (q : Cube S hM hR) (l : List (Cube S hM hR))
          (hq : (toDomainsDirichlet S hM hR hD).InD q)
          (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (Φ : Quad S N),
          Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw)
            (scalarWalk hD RW Fact.out q l hq hc).X Φ →
        ∀ (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (y : Bp S), y.1 ∈ enl q 4 →
          let Δ := DeltaS S.toDomSeq Φ.U (Wf S Φ.U)
          let H := hCDir (N := N) S hM hR hD
          let Gl := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)
          nrmB S (Lap 1 Φ.U (WalksG.walkTerm Δ H Gl q l f)) y ≤
            scalarWalkLapCoeff S N (dsf0 S) α' C₁ C₂ *
              ((B / (S.L : ℝ) ^ S.mM) * c) ^ l.length *
              ∑ y' ∈ ptsB hM hR (WalksG.lastCube q l),
                Real.exp (-(3 / 8 * dsf0 S / 2 * (scalarWalk hD RW Fact.out q l hq hc).dist y.1 y'.1)) *
                  nrmB S f y' := by
  obtain ⟨m₀, hm₀, a, ha, hFr⟩ := frames_of_admissible (N := N) G hGc hG hconn R.L R.three_le_L
  refine ⟨m₀, hm₀, a, ha, ?_⟩
  intro S hSL hM hR e m' hme heM hM₃ he hm hRe hTor hRM21 hr38 hr716 c hsumc ΩD hD hWD cw hcw h864 h486 B hB α' hCoef
    hc1 hc2 hc3 RW q l hq hc Φ hΦ f y hy
  intro Δ H Gl
  have hwide : SFBounds.WideDom S (S.ef ⁻¹' ΩD) := Fact.out
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hm2 : 2 ≤ m' := hm₀.trans hm
  have hR₀ : 21 * S.L ≤ S.L ^ (e - m') := by have h := hRe; rw [← hSL] at h; exact h
  have hLT : 10 < S.L ^ S.mT := by
    have : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
    omega
  have hRM8 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1 hM₃
    have hp : (0 : ℝ) < (S.L : ℝ) ^ 3 := by positivity
    nlinarith
  have hds := dsf0_pos S
  have hy9 : y.1 ∈ enl q 9 := by
    have h4 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    have := sM_pos (S := S) q.1
    show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast at h4 ⊢; linarith
  -- the frames of the cubes of the walk
  have hfr := fun c' hc' hc0 =>
    hFr S hSL hM hR hme heM he hm hRe hTor hRM21 hr38 hD cw hcw h864 h486 RW
      (scalarWalk hD RW Fact.out q l hq hc) Φ hΦ c' hc' hc0
  have hmem : ∀ z ∈ q :: l, (z, 0) ∈ (scalarWalk hD RW Fact.out q l hq hc).cubes := fun z hz =>
    List.mem_map_of_mem (f := fun c => (c, 0)) hz
  have hcube : ∀ z ∈ q :: l, CubeFrame hM hR hme heM hD Φ.U α' z := fun z hz => by
    obtain ⟨_, _, _, _, h⟩ := hfr (z, 0) (hmem z hz) rfl
    exact h
  obtain ⟨V, hUV, hdat, hVT, -⟩ := hfr (q, 0) (hmem q List.mem_cons_self) rfl
  have hK0 : 0 ≤ scalarWalkLapCoeff S N (dsf0 S) α' C₁ C₂ := le_max_left _ _
  have hds' := dsf0_pos S
  -- the Laplacian of the first factor, summed over all points of `𝐁` at the rate `3/8 δ_sf`
  have hLF : ∀ g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ,
      nrmB S (Lap 1 Φ.U ((H q * Gl q * H q) g)) y ≤ scalarWalkLapCoeff S N (dsf0 S) α' C₁ C₂ *
        ∑ z : Bp S, Real.exp (-(3 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S g z := fun g => by
    refine (lap_first_local hM hR hme heM hD hM₃ hm2 he hR₀ hwide hC₁ hLip hC₂ hSecond Φ.U V α' hdat q hq hUV g
      y).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    refine (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) / 8 ≤ 7 / 8) hds'.le)
        (S.dF_nonneg _ _)))) (nrmB_nonneg _ _)).trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun z => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  -- the walk term is the first factor applied to the chain of the others
  let P : Module.End ℂ (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
    piD (S.ef ⁻¹' ΩD)
  have hw : WalksG.walkTerm Δ H Gl q l f = (H q * Gl q * H q)
      (WalksG.applyE (fun r g => (P *
        (WalksG.Kp Δ (H r) * Gl r * H r)) g) l f) :=
    scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD Φ.U q l f
  rw [hw]
  cases l with
  | nil =>
    have hres : (H q * Gl q * H q) (WalksG.applyE (fun r g => (P *
        (WalksG.Kp Δ (H r) * Gl r * H r)) g) [] f) = (H q * Gl q * H q) (cubeRestrict hM hR q f) := by
      simp only [WalksG.applyE, mul_apply_eq_comp, H, hCDir_cubeRestrict]
    rw [hres]
    have hFFi' := hLF (cubeRestrict hM hR q f)
    refine hFFi'.trans ?_
    have hsum := sum_cubeRestrict hM hR q f (fun z => Real.exp (-(3 / 8 * dsf0 S * S.dF y.1 z.1)))
      (fun z => (Real.exp_pos _).le)
    have hterm : ∀ z ∈ ptsB hM hR q, Real.exp (-(3 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z ≤
        Real.exp (-(3 / 8 * dsf0 S / 2 * (scalarWalk hD RW Fact.out q [] hq hc).dist y.1 z.1)) *
          nrmB S f z := by
      intro z _
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (nrmB_nonneg _ _)
      have h1 := dist_single_le (ω := scalarWalk hD RW Fact.out q [] hq hc) (by rfl) hy9 z.1
      have h2 := S.dF_nonneg y.1 z.1
      nlinarith
    simp only [List.length_nil, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum hterm)) hK0
  | cons q1 l' =>
    have hFFi' := hLF (WalksG.applyE (fun r g => (P * (WalksG.Kp Δ (H r) * Gl r * H r)) g) (q1 :: l') f)
    refine hFFi'.trans ?_
    have hch := chain_rate hM hR hme heM hD Φ.U hM₃ hm2 he hR₀ hwide hC₁ hLip hC₂ hSecond hB hCoef
      (r := 3 / 8 * dsf0 S) (c := c) (by positivity) (by linarith) hsumc q1 l'
      (fun z hz => hcube z (List.mem_cons_of_mem q hz)) f y
      (fun y' => (scalarWalk hD RW Fact.out q (q1 :: l') hq hc).dist y.1 y'.1)
      (fun z _ => scalarWalk_isLow Fact.out hM₃ (q1 :: l') q hq hc y z hy9)
    have e1 : (q1 :: l').length = l'.length + 1 := rfl
    rw [e1, mul_assoc (scalarWalkLapCoeff S N (dsf0 S) α' C₁ C₂)]
    exact mul_le_mul_of_nonneg_left hch hK0

end CoreLean.WalkFamilies
