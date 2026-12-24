/-
`thm:small-field`(vi), the bounds in `L²` of the first group, for the operator `G'` at the concrete operators on the
torus (`𝐔 = e^{iX}`, `𝖺 = 1`): for `λ` supported in `Δ(y')` and `h` supported in `Δ(y)`, with the sums over the
fine lattice (the weights `a₀⁴` of the core's `L²`-norms cancel between the two sides), the differences at the
spacing `a₀`:
`‖hG'λ‖₂ ≤ a₀²L^{j+j'}e^{4δ}C_*e^{-δd(y, y')}‖h‖_∞‖λ‖₂`, `‖h∇G'λ‖₂ ≤ a₀·3L^{1+j'}e^{4δ}C_*e^{-δd}‖h‖_∞‖λ‖₂`,
`‖hG'∇^*λ‖₂ ≤ a₀L^je^{4δ}C_*e^{-δd}‖h‖_∞‖λ‖₂`, `‖h∇G'∇^*λ‖₂ ≤ 3Le^{4δ}C_*e^{-δd}‖h‖_∞‖λ‖₂`
(`SFBHyp.l2_bounds` for `ScalarHyp.sfbHyp`, `ops_bridge_torus`).
-/
module

public import CoreLean.SFL2

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing SFLocal

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

lemma sqrt_sum_le_of_pointwise {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, a i ≤ c ^ 2 * b i) (hb : ∀ i ∈ s, 0 ≤ b i) : √(∑ i ∈ s, a i) ≤ c * √(∑ i ∈ s, b i) := by
  have h1 : ∑ i ∈ s, a i ≤ c ^ 2 * ∑ i ∈ s, b i := by rw [Finset.mul_sum]; exact Finset.sum_le_sum h
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

/-- **`thm:small-field`(vi), first group, for `G'`, on the torus.** -/
theorem Gp_l2_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ}
      (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c)
      {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
      {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
      (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
      {lam : Site NF → Matrix (Fin N) (Fin N) ℂ} (hls : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → lam x = 0)
      {lam' : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ}
      (hls' : ∀ μ x, x ∉ Blk S.toDomSeq (jj y') y' → lam' μ x = 0),
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam x)) ≤
        SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh *
          (Csc S N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jj y' * √(∑ x, hs2 (lam x))))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ lam) x)) ≤
        SequenceAverages.a0 S * (3 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) *
          (Csc S N * Real.exp (2 * δ) * ((S.L : ℝ) ^ jj y' * √(∑ x, hs2 (lam x))))) ∧
      √(∑ x, h x ^ 2 * hs2 (SequenceOperators.Gp S hG (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
            (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') x)) ≤
        SequenceAverages.a0 S * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh *
          (Csc S N * Real.exp (2 * δ) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x)))) ∧
      √(∑ x, h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
          (SequenceOperators.Gp S hG (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
              (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x)) ≤
        3 * S.L * (Real.exp (2 * δ) * Real.exp (-(δ * S.dF y y')) * Hh) *
          (Csc S N * Real.exp (2 * δ) * √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) := by
  obtain ⟨c, hc, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨c, hc, fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXc hαc y y' hy hy' h Hh hHh hhs hhb lam hls lam'
    hls' => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have ha0 := SequenceAverages.a0_pos S
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc hαc ha
  have hUc := cfgX_mem_Gc S hXc
  have hblk : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → ∀ t : ℝ, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → True :=
    fun _ _ _ _ => trivial
  -- the hypotheses of `prop:sf-bounds` for `G'λ` and for `G'D^*λ'`
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have Hb1 := H.sfbHyp hy' (f := lam) (g := 0) (F := √(∑ x, hs2 (lam x))) (G := 0) (Real.sqrt_nonneg _) le_rfl
    (fun x hx => hls x (hsuppΔ x hx)) (fun μ x _ => rfl)
    (fun x => by
      rw [hs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun x => hs2 (lam x)) (fun _ _ => hs2_nonneg _)
        (Finset.mem_univ x)))
    (fun μ x => by simp [hs, hs2, ntr])
  have Hb2 := H.sfbHyp hy' (f := 0) (g := lam') (F := 0) (G := √(∑ x, ∑ μ : Fin 4, hs2 (lam' μ x))) le_rfl
    (Real.sqrt_nonneg _) (fun x _ => rfl) (fun μ x hx => hls' μ x (hsuppΔ x hx))
    (fun x => by simp [hs, hs2, ntr])
    (fun μ x => by
      rw [hs]; refine Real.sqrt_le_sqrt ?_
      calc hs2 (lam' μ x) ≤ ∑ μ' : Fin 4, hs2 (lam' μ' x) :=
            Finset.single_le_sum (f := fun μ' => hs2 (lam' μ' x)) (fun _ _ => hs2_nonneg _) (Finset.mem_univ μ)
        _ ≤ ∑ x', ∑ μ' : Fin 4, hs2 (lam' μ' x') :=
            Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, hs2 (lam' μ' x'))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ x))
  obtain ⟨b1, b2⟩ := Hb1.l2_bounds hy (fun k x hx => hls x hx) (fun k μ x _ => rfl) hHh hhs hhb
  obtain ⟨b3, b4⟩ := Hb2.l2_bounds hy (fun k x _ => rfl) (fun k μ x hx => hls' μ x hx) hHh hhs hhb
  simp only [nsq_one, Pi.zero_apply, map_zero, add_zero, zero_add] at b1 b2 b3 b4
  have hz2 : (hs2 (0 : Mat)) = 0 := by simp [hs2, ntr]
  simp only [hz2, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, add_zero, zero_add] at b1 b2 b3 b4
  -- the scalings
  set u1 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ lam
  set u2 := Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ (SequenceOperators.Ds1L a1 (cfgX X) lam')
  have hπx : ∀ (g : Site NF → Mat) x, SequenceOperators.piF0 hG Set.univ g x = piProj hG (g x) := fun g x => by
    simp [SequenceOperators.piF0, Set.indicator_apply]
  have hproj2 : ∀ Z : Mat, hs2 (piProj hG Z) ≤ hs2 Z := fun Z => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG Z) 2
  have hsmul2 : ∀ (a : ℂ) (Z : Mat), hs2 (a • Z) = ‖a‖ ^ 2 * hs2 Z := RegularAverages.hs2_smul
  have e1 : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (cfgX X) 1 Set.univ lam x = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • piProj hG (u1 x) := fun x => by
    rw [hGp]; simp only [LinearMap.smul_apply, Module.End.mul_apply, Pi.smul_apply]; rw [hπx]
  have e2 : ∀ ν x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        lam) x = ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (Dfw 1 (cfgX X) ν u1 x) := fun ν x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ lam = (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • SequenceOperators.piF0 hG Set.univ u1 := by
      rw [hGp]; rfl
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u1 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    congr 1; field_simp
  have e3 : ∀ x, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
      1 Set.univ (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') x =
      ((SequenceAverages.a0 S : ℝ) : ℂ) • piProj hG (u2 x) := fun x => by
    rw [hGp, Ds1L_scale]
    simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, Pi.smul_apply, smul_smul]
    rw [hπx]
    congr 1; field_simp
  have e4 : ∀ ν x, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν
      (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ
        (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam')) x =
      piProj hG (Dfw 1 (cfgX X) ν u2 x) := fun ν x => by
    have e : SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ (SequenceOperators.Ds1L (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) lam') =
        ((SequenceAverages.a0 S : ℝ) : ℂ) • SequenceOperators.piF0 hG Set.univ u2 := by
      rw [hGp, Ds1L_scale]
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, smul_smul]
      congr 1; field_simp
    rw [e, Dfw_scale, ← Dfw_comm_pi S hG (cfgX X) hUc ν u2 x]
    simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, ← smul_sub, smul_smul]
    rw [one_mul, inv_mul_cancel₀ ha, one_smul]
  have hn1 : ‖((SequenceAverages.a0 S : ℝ) : ℂ)‖ = SequenceAverages.a0 S := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S ^ 2) (b := fun x => h x ^ 2 * hs2 (u1 x))
      (by positivity) (fun x _ => ?_)
      (fun x _ => mul_nonneg (sq_nonneg _) (hs2_nonneg _))).trans (mul_le_mul_of_nonneg_left b1 (by positivity))
    beta_reduce
    rw [e1, hsmul2, norm_pow, hn1, ← pow_mul]
    have := hproj2 (u1 x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ (2 * 2) * hs2 (piProj hG (u1 x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ (2 * 2) * hs2 (u1 x)) := by gcongr
      _ = SequenceAverages.a0 S ^ (2 * 2) * (h x ^ 2 * hs2 (u1 x)) := by ring
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S)
      (b := fun x => h x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw 1 (cfgX X) ν u1 x)) ha0.le (fun x _ => ?_)
      (fun x _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => hs2_nonneg _))).trans
      (mul_le_mul_of_nonneg_left b2 ha0.le)
    simp only [e2, hsmul2, hn1]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν _ => ?_
    have := hproj2 (Dfw 1 (cfgX X) ν u1 x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (piProj hG (Dfw 1 (cfgX X) ν u1 x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (Dfw 1 (cfgX X) ν u1 x)) := by gcongr
      _ = SequenceAverages.a0 S ^ 2 * (h x ^ 2 * hs2 (Dfw 1 (cfgX X) ν u1 x)) := by ring
  · refine (sqrt_sum_le_of_pointwise _ (c := SequenceAverages.a0 S) (b := fun x => h x ^ 2 * hs2 (u2 x)) ha0.le
      (fun x _ => ?_)
      (fun x _ => mul_nonneg (sq_nonneg _) (hs2_nonneg _))).trans (mul_le_mul_of_nonneg_left b3 ha0.le)
    beta_reduce
    rw [e3, hsmul2, hn1]
    have := hproj2 (u2 x)
    calc h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (piProj hG (u2 x)))
        ≤ h x ^ 2 * (SequenceAverages.a0 S ^ 2 * hs2 (u2 x)) := by gcongr
      _ = SequenceAverages.a0 S ^ 2 * (h x ^ 2 * hs2 (u2 x)) := by ring
  · refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)) b4
    simp only [e4]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hproj2 _) (sq_nonneg _)

section L2G

open SequenceOperators CompressedInverse

lemma sum_nsq_proj_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (J : Fin 4 → Site NF → Mat) :
    ∑ x, (nsq fun k => piProj hG (J k x)) ≤ ∑ x, nsq fun k => J k x :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => by
    rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG _) 2

/-- **`thm:small-field`(vi), first group, for `G`** at the concrete operator: for `J`, `K` supported in `Δ(y')`
and `h` supported in `Δ(y)`, `‖hG(J + D^*K)‖₂ ≤ a₀²a_je^{2δ₁}e^{-δ₁d}‖h‖_∞M₂` and
`‖h∇G(J + D^*K)‖₂ ≤ a₀²·3Le^{2δ₁}e^{-δ₁d}‖h‖_∞M₂`, `M₂ = C_*e^{2δ₁}(a_{j'}‖J‖₂ + ‖K‖₂)` (the differences at the
spacing `1`). -/
theorem Gs_l2_of [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} (V : VecHyp S hG X (Wf S (cfgX X)) (QOpc S X) α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat}
    (hJs : ∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0)
    (hKs : ∀ μ k x, x ∉ Blk S.toDomSeq (jj y') y' → K μ k x = 0)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh) :
    √(∑ x, h x ^ 2 * nsq fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X)
        1 Set.univ ha (J + DsU S X K) k x) ≤
      SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh *
        (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
          √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) ∧
    √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (Gs S hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X K) k) x) ≤
      SequenceAverages.a0 S ^ 2 * (3 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
        (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
          √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  have ha0 := SequenceAverages.a0_pos S
  have hCs := V.CsV_ge_one
  set MJ := √(∑ x, nsq fun k => J k x)
  set MK := √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)
  have hsuppΔ : ∀ x, (S.L : ℝ) ^ jj y' ≤ (dinf x y' : ℝ) → x ∉ Blk S.toDomSeq (jj y') y' :=
    fun x hx hm => absurd (dinf_lt_of_blk S hm) (not_lt.2 hx)
  have hJb : ∀ x, nsq (fun k => J k x) ≤ MJ ^ 2 := fun x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    exact Finset.single_le_sum (f := fun x => nsq fun k => J k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  have hKb : ∀ μ x, nsq (fun k => K μ k x) ≤ MK ^ 2 := fun μ x => by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    calc nsq (fun k => K μ k x) ≤ ∑ μ' : Fin 4, nsq fun k => K μ' k x :=
          Finset.single_le_sum (f := fun μ' => nsq fun k => K μ' k x) (fun _ _ => nsq_nonneg _) (Finset.mem_univ μ)
      _ ≤ ∑ x', ∑ μ' : Fin 4, nsq fun k => K μ' k x' :=
          Finset.single_le_sum (f := fun x' => ∑ μ' : Fin 4, nsq fun k => K μ' k x')
            (fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _) (Finset.mem_univ x)
  -- the bound for the solutions `v` of the compressed equation
  have hprop : ∀ v, piF1 hG Set.univ v = v → piF1 hG Set.univ (TU S hG X (Wf S (cfgX X)) (QOpc S X) v) =
      piF1 hG Set.univ (J + DsU S X K) →
      √(∑ x, h x ^ 2 * nsq fun k => v k x) ≤ (S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) *
          Hh * (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK)) ∧
        √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (v k) x) ≤
          3 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
            (CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK)) := by
    intro v hv hT
    have Hb := V.sfbHyp hy' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun k x hx => hJs k x (hsuppΔ x hx))
      (fun μ k x hx => hKs μ k x (hsuppΔ x hx)) hJb hKb hv hT
    obtain ⟨b1, b2⟩ := Hb.l2_bounds hy (fun k x hx => by simp only [hJs k x hx]; exact V.proj_zero')
      (fun k μ x hx => by simp only [hKs μ k x hx]; exact V.proj_zero') hHh hhs hhb
    have hJ' : √(∑ x, nsq fun k => piProj hG (J k x)) ≤ MJ := Real.sqrt_le_sqrt (sum_nsq_proj_le S hG J)
    have hK' : √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K μ k x)) ≤ MK :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
        Finset.sum_le_sum fun k _ => by
          rw [← hs_sq, ← hs_sq]; exact pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG _) 2)
    have hmono : CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' *
          √(∑ x, nsq fun k => piProj hG (J k x)) + √(∑ x, ∑ μ : Fin 4, nsq fun k => piProj hG (K μ k x))) ≤
        CsV S N δ0 α₁ c * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * MJ + MK) := by
      have : (S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => piProj hG (J k x)) ≤ (S.L : ℝ) ^ jj y' * MJ :=
        mul_le_mul_of_nonneg_left hJ' (by positivity)
      have hp : 0 ≤ CsV S N δ0 α₁ c * Real.exp (2 * δ₁) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hp
    exact ⟨b1.trans (mul_le_mul_of_nonneg_left hmono (by have := V.hδ₁0; positivity)),
      b2.trans (mul_le_mul_of_nonneg_left hmono (by have := V.hδ₁0; positivity))⟩
  have key := Gs_decay S hG X _ ha hGs J K _ ⟨hU, hprop⟩
  obtain ⟨k1, k2⟩ := key
  simp only [Pi.smul_apply] at k1 k2
  have hD : ∀ (a : ℂ) (f : Site NF → Mat) ν x, Dfw 1 (cfgX X) ν (a • f) x = a • Dfw 1 (cfgX X) ν f x :=
    fun a f ν x => by simp only [Dfw, Pi.smul_apply, Ad_smul, inv_one, one_smul, smul_sub]
  simp only [hD] at k2
  have hns : ∀ (w : Fin 4 → Mat), (nsq fun k => ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • w k) =
      ((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * nsq w := fun w => by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RegularAverages.hs2_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  simp only [hns] at k1 k2
  have hpos : 0 < (SequenceAverages.a0 S ^ 2)⁻¹ := by positivity
  have hsc : ∀ (b : Site NF → ℝ), (∀ x, 0 ≤ b x) →
      √(∑ x, h x ^ 2 * (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * b x)) = (SequenceAverages.a0 S ^ 2)⁻¹ *
        √(∑ x, h x ^ 2 * b x) := fun b hb => by
    rw [show (∑ x, h x ^ 2 * (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * b x)) =
      ((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * ∑ x, h x ^ 2 * b x by rw [Finset.mul_sum]; congr 1; funext x; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  rw [hsc _ (fun _ => nsq_nonneg _), inv_mul_le_iff₀ (by positivity)] at k1
  have k2' : √(∑ x, h x ^ 2 * ∑ ν : Fin 4, (((SequenceAverages.a0 S ^ 2)⁻¹) ^ 2 * nsq fun k =>
      Dfw 1 (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (J + DsU S X K) k) x)) = (SequenceAverages.a0 S ^ 2)⁻¹ * √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k =>
      Dfw 1 (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha
        (J + DsU S X K) k) x) := by
    rw [← hsc _ (fun _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _)]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Finset.mul_sum]
  rw [k2', inv_mul_le_iff₀ (by positivity)] at k2
  exact ⟨k1, k2⟩

end L2G

section L2GT

open SequenceOperators CompressedInverse

set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`thm:small-field`(vi), first group, for `G`, on the torus**: with the hypotheses of `Gs_bounds_torus`, for `J`,
`K` supported in `Δ(y')` and `h` supported in `Δ(y)`, `‖hG(J + D^*K)‖₂ ≤ a₀²a_je^{2δ₁}e^{-δ₁d}‖h‖_∞M₂` and
`‖h∇G(J + D^*K)‖₂ ≤ a₀²·3Le^{2δ₁}e^{-δ₁d}‖h‖_∞M₂`, `M₂ = C_*e^{2δ₁}(a_{j'}‖J‖₂ + ‖K‖₂)`. -/
theorem Gs_l2_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ0)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {J : Fin 4 → Site NF → Mat} {K : Fin 4 → Fin 4 → Site NF → Mat},
        (∀ k x, x ∉ Blk S.toDomSeq (jj y') y' → J k x = 0) → (∀ μ k x, x ∉ Blk S.toDomSeq (jj y') y' → K μ k x = 0) →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        √(∑ x, h x ^ 2 * nsq fun k => Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X K) k x) ≤
          SequenceAverages.a0 S ^ 2 * ((S.L : ℝ) ^ jj y * Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh *
            (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
              √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) ∧
        √(∑ x, h x ^ 2 * ∑ ν : Fin 4, nsq fun k => Dfw 1 (cfgX X) ν (Gs S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 Set.univ ha (J + DsU S X K) k) x) ≤
          SequenceAverages.a0 S ^ 2 * (3 * S.L * (Real.exp (2 * δ₁) * Real.exp (-(δ₁ * S.dF y y')) * Hh) *
            (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁) * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ jj y' * √(∑ x, nsq fun k => J k x) +
              √(∑ x, ∑ μ : Fin 4, nsq fun k => K μ k x)))) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_torus h₀ hh₀ G hGc hG hN
  refine ⟨min c1 c, Ko, C, Ko', C', lt_min hc1 hc', hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG H hsmallTb hXc (lt_of_lt_of_le hαc (min_le_right _ _)) (hKαc.trans (min_le_right _ _))
    (hKαc'.trans (min_le_right _ _)) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, hGs⟩ := hB S rfl hRM2' hn hGG H hRMb hRMs4 hsmallTb hXc (lt_of_lt_of_le hαc (min_le_left _ _)) ha
  exact fun {_ _} hy hy' {_ _} hJs hKs {_ _} hHh hhs hhb => Gs_l2_of S V hU ha hGs hy hy' hJs hKs hHh hhs hhb

end L2GT

end SFBounds
end CoreLean

end
