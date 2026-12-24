/-
`lem:walk-units`(ii) for `ζ𝒟Fλ` on the given sequence (BALABAN_CORE.tex): the Hölder norm at the scale `j(y)`, formed with
the transports of `𝐔`, of `ζ𝒟_{𝐔,κ}Fμ` for `y ∈ ptsQ` and `ζ` supported in `Δ̃(y)`, by
`Σ_{z ∈ ptsQ} Ke^{-δd(y, z)}ν_z + 12Lα₁·Z_∞√N Σ_{z ∈ ptsQ} C_1e^{(7/8)δ(8L+2)}e^{-(7/8)δd(y, z)}ν_z`.

* `QDF`, `holder_DF2'`: the coefficient of `e^{-δd(y, y')}M₀` in `holder_DF2`;
* `Cu1_mono`: the constant of `units_i_S` is non-negative and increasing in the scale;
* `val_gauge_of_near`: `𝐔 = V^u` on a bond whose two ends lie in a set on which `𝐔 = V^u` on the bonds from its sites;
* `units_ii_DF_S`: `eq:unit-conversion` (`holderNorm_cmp_end`, the sup part from `units_i_S` at the blocks of `ptsQ`,
  which are the only ones on which `𝒟Fμ` does not vanish) and the frame bound `holder_DF2'` transferred by `S_level_H`.
-/
module

public import CoreLean.WalkUnitsHS
public import CoreLean.LipSteps
public import CoreLean.WalkUnitsL2SDD
public import CoreLean.WalkUnitsL2SW2

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The coefficient of `e^{-δd(y, y')}M₀` in `holder_DF2`, at the scale `j`. -/
def QDF (T : SeqDom) (N : ℕ) (δ α₁ β m1 m2 Zβ Zi : ℝ) (j : ℕ) : ℝ :=
  (Zβ + Zi * m1 * (T.L : ℝ) ^ j + Zi) * (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * ((T.L : ℝ) ^ j)⁻¹ ^ 2) +
    (Zi + Zβ) * (Real.sqrt N * (m1 * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * ((T.L : ℝ) ^ j)⁻¹) *
        Real.exp (8 * T.L * δ)) +
      (T.L : ℝ) ^ j * (m1 * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) +
          24 * α₁ * (T.L : ℝ) ^ 2 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) *
          ((T.L : ℝ) ^ 2 * ((T.L : ℝ) ^ j)⁻¹ ^ 2) * Real.exp (8 * T.L * δ) +
        6 * (α₁ * T.L * ((T.L : ℝ) ^ j)⁻¹) * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
          (T.L * ((T.L : ℝ) ^ j)⁻¹) * Real.exp (8 * T.L * δ))) +
        m2 * (C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L * ((T.L : ℝ) ^ j)⁻¹) * Real.exp (8 * T.L * δ)))))

section Frame

variable [NeZero N] {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

/-- The first Hölder bound on the retained domain with its coefficient `QDF`. -/
theorem holder_DF2_on' {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x')
    (hm20 : 0 ≤ m2)
    (hm2 : ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (z : Site (SequenceAverages.N0 T)), z ∈ ΩD →
      |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    (b : Bool) (κ : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {lam : Site (SequenceAverages.N0 T) → Mat}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h lam) x) ≤
      QDF T N δ α₁ β m1 m2 Zβ Zi ((T.toDomSeq).sc y) *
        (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0) := by
  refine (holder_DF2_on H h hh1 hm1 hhl hm20 hm2 b κ hy' hΛ hsupp hbd hβ0 hβ1 ζ hZβ hZi hζs hζb hζm).trans (le_of_eq ?_)
  unfold QDF
  ring

/-- The first Hölder bound with its coefficient `QDF`. -/
theorem holder_DF2' {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x')
    (hm2 : ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (z : Site (SequenceAverages.N0 T)),
      |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    (b : Bool) (κ : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {lam : Site (SequenceAverages.N0 T) → Mat}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β) :
    Transports.holderNorm T.L ((T.toDomSeq).sc y) SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h lam) x) ≤
      QDF T N δ α₁ β m1 m2 Zβ Zi ((T.toDomSeq).sc y) *
        (Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0) :=
  holder_DF2_on' H h hh1 hm1 hhl ((abs_nonneg _).trans (hm2 true 0 true 0 y))
    (fun a i a' i' z _ => hm2 a i a' i' z) b κ hy' hΛ hsupp hbd hβ0 hβ1 ζ hZβ hZi hζs hζb hζm

end Frame

/-- **The constant of `units_i_S` is non-negative and increasing in the scale.** -/
lemma Cu1_mono (T : SeqDom) (N : ℕ) {δ α₁ m1 : ℝ} (hα0 : 0 ≤ α₁) (hm1 : 0 ≤ m1) {j j' : ℕ} (hjj : j ≤ j') :
    0 ≤ Cu1 T N δ α₁ m1 j ∧ Cu1 T N δ α₁ m1 j ≤ Cu1 T N δ α₁ m1 j' := by
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have hCd : 0 ≤ Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
    unfold Cd Ksfb CTh CF; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
    positivity
  have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
  have hCg : 0 ≤ Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ := by unfold Cg; positivity
  have hCv : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold Cv; positivity
  have hA : 0 ≤ 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ +
      8 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by positivity
  have hB : 0 ≤ 2 * m1 * Real.exp (7 / 8 * δ * (T.L + 2)) * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by positivity
  have hp1 : (T.L : ℝ) ^ j ≤ (T.L : ℝ) ^ j' := pow_le_pow_right₀ hL1 hjj
  have hp2 : (T.L : ℝ) ^ (2 * j) ≤ (T.L : ℝ) ^ (2 * j') := pow_le_pow_right₀ hL1 (by omega)
  unfold Cu1
  constructor
  · positivity
  · exact add_le_add (mul_le_mul_of_nonneg_left hp1 hA) (mul_le_mul_of_nonneg_left hp2 hB)

/-- **`𝐔 = V^u` on a bond whose two ends lie in a set on which `𝐔 = V^u` on the bonds from its sites.** -/
lemma val_gauge_of_near {n : ℕ} (U V : Config N n) (u : Site n → GLN) (A : Set (Site n))
    (hb : ∀ μ z, z ∈ A → U μ z = V.gauge u μ z) (b : Bond n) (h1 : b.site ∈ A) (h2 : b.plus ∈ A) :
    U.val b = (V.gauge u).val b := by
  cases hp : b.pos
  · have e : b.plus = b.site - unit n b.dir := by simp [Bond.plus, hp]
    simp only [Config.val, hp, Bool.false_eq_true, if_false]
    rw [hb _ _ (e ▸ h2)]
  · simp only [Config.val, hp, if_true]
    exact hb _ _ h1

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
/-- **`lem:walk-units`(ii), `ζ𝒟Fλ` on the given sequence**, with the transports of `𝐔`, at the scale `j(y)`. -/
theorem units_ii_DF_S [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (b : Bool) (κ : Fin 4) {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y) ^ β)
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z) :
    Transports.holderNorm S.L ((S.toDomSeq).sc y) U β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U μ) x) ≤
      ∑ z ∈ ptsQ hM hR (q := q), (QDF (cubeT hM hR hq hme heM) N δ α₁ β (mh1 hM hR (q := q) C1)
          (mh2 hM hR (q := q) C1 C2) Zβ Zi ((S.toDomSeq).sc y) *
          (16 * S.L * Csc (cubeT hM hR hq hme heM) N * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y))) *
        (Real.exp (-(δ * S.dF y z)) * ν z) +
      12 * S.L * α₁ * (Zi * (Real.sqrt N * ∑ z ∈ ptsQ hM hR (q := q),
        (Cu1 (cubeT hM hR hq hme heM) N δ α₁ (mh1 hM hR (q := q) C1) ((S.toDomSeq).sc y + 2) *
          Real.exp (7 / 8 * δ * (8 * S.L + 2))) * (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z))) := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set X := truncD T ΩD B
  set V := cfgX X
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set m2 := mh2 hM hR (q := q) C1 C2
  set FV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := FL T V (Wf T V) ΩD h
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1 := fun μ z =>
    hW_first hM hR hC10 hC1 q z μ
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hm2 : ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (z : Site (SequenceAverages.N0 S)),
      |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2 := fun b κ b' ν z =>
    hW_second_sh hM hR hC10 hC1 hC20 hC2 q z b κ b' ν
  have hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x' :=
    LipSteps.lip_of_steps h (fun z μ => (hm1 μ z).1)
  have hyS : y ∈ detB S.toDomSeq := (Finset.mem_filter.1 hy).1
  obtain ⟨hyT, hscy⟩ := ptsQ_T hM hR hq hme heM hM3 hy
  have hsy := ptsQ_scale hM hR hq hM3 hy
  have hay : (1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := one_le_pow₀ hL1
  have hsupp : ∀ x, ζ x ≠ 0 → (dinf x y : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y := fun x hx => by
    by_contra hc; push_neg at hc; exact hx (hζs x hc)
  have hmemD : ∀ x, (dinf x y : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y → x ∈ ΩD := fun x hx =>
    tilde_mem_cubeD hM hR hq hme heM hM3 hy hx
  have hnear : ∀ x, (dinf x y : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y → x ∈ nearD T ΩD := fun x hx =>
    mem_nearD_of_mem (hmemD x hx)
  -- the number of the transports
  have hα32 : 32 * T.L * α₁ ≤ 1 := by
    have h64 := H.hα
    have : 32 * (T.L : ℝ) * α₁ ≤ 64 * (T.L : ℝ) ^ 2 * α₁ := by
      have hL1' : (1 : ℝ) ≤ T.L := hL1
      nlinarith [mul_nonneg hα0 (by linarith : (0 : ℝ) ≤ T.L)]
    linarith
  have hRM3 : 3 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h8 := H.hRM8
    have hL1' : (1 : ℝ) ≤ T.L := hL1
    nlinarith
  have hi : (S.toDomSeq).sc y ≤ T.k := hscy ▸ (T.toDomSeq).sc_le y
  -- the sup part
  have hCu := Cu1_mono T N (δ := δ) hα0 hm10 (j := (S.toDomSeq).sc y + 2) le_rfl
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (12 * S.L : ℝ) ≤ S.R := by exact_mod_cast hR
    have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
    push_cast
    nlinarith
  have hF : ∀ x, ‖((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U μ) x‖ ≤
      Zi * (Real.sqrt N * ∑ z ∈ ptsQ hM hR (q := q),
        (Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y + 2) * Real.exp (7 / 8 * δ * (8 * S.L + 2))) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z)) := by
    intro x
    have hsum0 : 0 ≤ ∑ z ∈ ptsQ hM hR (q := q),
        (Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y + 2) * Real.exp (7 / 8 * δ * (8 * S.L + 2))) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg hCu.1 (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (hν0 z))
    by_cases hfx : ((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U μ) x = 0
    · rw [hfx, norm_zero]; positivity
    have hζx : ζ x ≠ 0 := fun h0 => hfx (by rw [h0]; simp)
    have hDx : Dd b U κ (FU hM hR hq hme heM U μ) x ≠ 0 := fun h0 => hfx (by rw [h0, smul_zero])
    -- the block of `x` is one of `ptsQ`
    have hbx : bc S.toDomSeq x ∈ ptsQ hM hR (q := q) := by
      have hw : ∃ w, Blocks.dinf w x ≤ 1 ∧ h w ≠ 0 := by
        by_contra hc
        push_neg at hc
        apply hDx
        have hz1 : FU hM hR hq hme heM U μ x = 0 := by
          show hmul h (Gp' T.toDomSeq U (Wf T U) ΩD (hmul h μ)) x = 0
          simp only [hmul, hc x (by rw [dinf_self'' S x]; omega), Complex.ofReal_zero, zero_smul]
        have hz2 : FU hM hR hq hme heM U μ (x + sh b κ) = 0 := by
          show hmul h (Gp' T.toDomSeq U (Wf T U) ΩD (hmul h μ)) (x + sh b κ) = 0
          simp only [hmul, hc (x + sh b κ) (dinf_sh_le b κ x), Complex.ofReal_zero, zero_smul]
        have := Dd_congr_at b U κ (l := FU hM hR hq hme heM U μ) (l' := 0) (w := x)
          (by rw [hz1]; rfl) (by rw [hz2]; rfl)
        rw [this]
        cases b
        · rw [Dd_false]; simp [Dbw, Ad]
        · rw [Dd_true]; simp [Dfw, Ad]
      obtain ⟨w, hw1, hw2⟩ := hw
      exact Finset.mem_filter.2 ⟨bc_mem_detB S x, x, rfl, w, hw1, hw2⟩
    have hu1 := units_i_S hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hC20 hC2 hbx rfl μ ν hν0
      (fun z hz x' hx' => hν z hz x' hx') κ
    have hDb : hs (Dd b U κ (FU hM hR hq hme heM U μ) x) ≤ ∑ z ∈ ptsQ hM hR (q := q),
        Cu1 T N δ α₁ m1 ((S.toDomSeq).sc (bc S.toDomSeq x)) *
          (Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z) := by
      cases b
      · rw [Dd_false]; exact hu1.2.1
      · rw [Dd_true]; exact hu1.1
    have hsbx := ptsQ_scale hM hR hq hM3 hbx
    have hCx := (Cu1_mono T N (δ := δ) hα0 hm10 (j := (S.toDomSeq).sc (bc S.toDomSeq x))
      (j' := (S.toDomSeq).sc y + 2) (by omega))
    have hdx : (dinf x y : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y := by linarith [hsupp x hζx]
    have hdF : ∀ z, S.dF y z ≤ (8 * S.L + 2) + S.dF (bc S.toDomSeq x) z := fun z => by
      have t1 := S.dF_triangle y x z
      have t2 := S.dF_triangle x (bc S.toDomSeq x) z
      have t3 := dF_cube_le (S := S) hRMS hdx
      have t4 := dF_bc_le (S := S) x
      linarith
    have hterm : ∀ z ∈ ptsQ hM hR (q := q), Cu1 T N δ α₁ m1 ((S.toDomSeq).sc (bc S.toDomSeq x)) *
        (Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z) ≤
        (Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y + 2) * Real.exp (7 / 8 * δ * (8 * S.L + 2))) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) := fun z _ => by
      have he : Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) ≤
          Real.exp (7 / 8 * δ * (8 * S.L + 2)) * Real.exp (-(7 / 8 * δ * S.dF y z)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (hdF z) (by positivity : (0 : ℝ) ≤ 7 / 8 * δ)
        linarith
      have hν' := hν0 z
      calc Cu1 T N δ α₁ m1 ((S.toDomSeq).sc (bc S.toDomSeq x)) *
            (Real.exp (-(7 / 8 * δ * S.dF (bc S.toDomSeq x) z)) * ν z)
          ≤ Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y + 2) *
            ((Real.exp (7 / 8 * δ * (8 * S.L + 2)) * Real.exp (-(7 / 8 * δ * S.dF y z))) * ν z) :=
            mul_le_mul hCx.2 (mul_le_mul_of_nonneg_right he hν') (by positivity) hCu.1
        _ = _ := by ring
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |ζ x| * ‖Dd b U κ (FU hM hR hq hme heM U μ) x‖
        ≤ Zi * (Real.sqrt N * hs (Dd b U κ (FU hM hR hq hme heM U μ) x)) :=
          mul_le_mul (hζb x) (opNorm_le_sqrt_mul_hs _) (norm_nonneg _) hZi
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hZi
          exact hDb.trans (Finset.sum_le_sum hterm)
  -- the pairs which enter
  have hpairs : ∀ x x' (γ : List (Bond (SequenceAverages.N0 T))), x ≠ x' → Blocks.d1 x x' ≤ T.L ^ (S.toDomSeq).sc y →
      Transports.IsShortest x x' γ → ((ζ x' : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U μ) x' ≠ 0 →
        (∀ bd ∈ γ, U.val bd = ((cfgX X).gauge u).val bd) ∧
          ∃ z, T.ef z ∈ T.Ω ((S.toDomSeq).sc y) ∧ Blocks.dinf x' z ≤ T.L ^ (S.toDomSeq).sc y := by
    intro x x' γ hne hd hγ hfx
    have hζx : ζ x' ≠ 0 := fun h0 => hfx (by rw [h0]; simp)
    have hx'y := hsupp x' hζx
    have hdR : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := by exact_mod_cast hd
    have hbtw := Transports.between_of_shortest hγ
    have hp : ∀ p, Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x' → p ∈ nearD T ΩD := fun p hp => by
      have h1 : (@Blocks.d1 (SequenceAverages.N0 S) p x' : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) x x' := by
        exact_mod_cast (show Blocks.d1 p x' ≤ Blocks.d1 x x' by omega)
      have t1 : (@Blocks.dinf (SequenceAverages.N0 S) p y : ℝ) ≤
          @Blocks.dinf (SequenceAverages.N0 S) p x' + @Blocks.dinf (SequenceAverages.N0 S) x' y := by
        exact_mod_cast Blocks.dinf_triangle p x' y
      have t2 : (@Blocks.dinf (SequenceAverages.N0 S) p x' : ℝ) ≤ @Blocks.d1 (SequenceAverages.N0 S) p x' := by
        exact_mod_cast Blocks.dinf_le_d1 p x'
      have hdR' : (@Blocks.d1 (SequenceAverages.N0 S) x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := hdR
      exact hnear p (by linarith)
    refine ⟨fun bd hbd => val_gauge_of_near U V u (nearD T ΩD) hbond bd (hp _ (hbtw bd hbd).1)
      (hp _ (hbtw bd hbd).2), y, hscy ▸ T.ef_mem_sc y, ?_⟩
    have : (Blocks.dinf x' y : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := hx'y.le
    exact_mod_cast this
  have hcmp := Transports.holderNorm_cmp_end T H.hX hα0 hα32 hRM3 hi U u hu hβ0.le hβ1.le
    (fun x => ((ζ x : ℝ) : ℂ) • Dd b U κ (FU hM hR hq hme heM U μ) x) hF hpairs
  refine hcmp.trans (add_le_add ?_ le_rfl)
  -- the frame bound on the given sequence
  have hK0 : 0 ≤ QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y) := by
    have hζsT : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0 := by rw [hscy]; exact hζs
    have hζmT : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
        |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β := by rw [hscy]; exact hζm
    have hb0 := holder_DF2' H h hh1 hm1 hhl hm2 b κ hyT zero_le_one (lam := 0) (fun _ _ => rfl)
      (fun x' => by rw [Pi.zero_apply, SupportCont.hs_zero]; exact zero_le_one) hβ0 hβ1 ζ hZβ hZi hζsT hζb hζmT
    rw [hscy] at hb0
    have hP : 0 < Real.exp (-phiY T δ y y) * M0 T (Csc T N) y 1 0 := by
      unfold M0 Csc; positivity
    have h0 := Transports.holderNorm_nonneg.trans hb0
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h0) hP
  have hKK : 0 ≤ QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y) *
      (16 * S.L * Csc T N * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)) := by
    have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
    positivity
  refine S_level_H hM hR hq hme heM u hu (DdL b U κ ∘ₗ FU hM hR hq hme heM U) (DdL b V κ ∘ₗ FV) ζ hKK hδ.le
    (fun μ' x hx => ?_) (fun x l l' hll => ?_) (fun z hz l hl Λ hΛ hlb => ?_) μ ν hν0 hν
  · -- the gauge transformation
    have hx1 := hsupp x hx
    have hxN : x ∈ nearD T ΩD := hnear x (by linarith)
    have hx1N : (x - unit (SequenceAverages.N0 S) κ : Site (SequenceAverages.N0 S)) ∈ nearD T ΩD := by
      have t1 : (Blocks.dinf (x - unit (SequenceAverages.N0 S) κ) y : ℝ) ≤
          Blocks.dinf (x - unit (SequenceAverages.N0 S) κ) x + Blocks.dinf x y := by
        exact_mod_cast Blocks.dinf_triangle _ x y
      have t2 : (Blocks.dinf (x - unit (SequenceAverages.N0 S) κ) x : ℝ) ≤ 1 := by exact_mod_cast dinf_sub_unit x κ
      exact hnear _ (by linarith)
    show Dd b U κ (FU hM hR hq hme heM U μ') x = Ad (u x) (Dd b V κ (FV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) x)
    rw [show FU hM hR hq hme heM U μ' = SFCov.AdL0 T u (FV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ')) from
      FL_gauge (T := T) ΩD U V u hGp h μ']
    exact Dd_gauge_at b U V u κ x (hbond κ x hxN) (hbond κ _ hx1N) _
  · -- the locality
    have hm : hmul h l = hmul h l' := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · simp only [hmul, hll z ⟨z, by rw [dinf_self'' S z]; omega, hz⟩]
    show Dd b V κ (FV l) x = Dd b V κ (FV l') x
    exact congrArg (fun w => Dd b V κ (hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w)) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hζsT : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0 := by rw [hscy]; exact hζs
    have hζmT : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
        |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β := by rw [hscy]; exact hζm
    have hb := holder_DF2' H h hh1 hm1 hhl hm2 b κ hzT hΛ hlT hlb hβ0 hβ1 ζ hZβ hZi hζsT hζb hζmT
    rw [hscy] at hb
    refine hb.trans ?_
    have hM0 : M0 T (Csc T N) z Λ 0 ≤
        16 * S.L * Csc T N * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y) * Λ := by
      unfold M0
      rw [hscz]
      have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
      have hp : (S.L : ℝ) ^ (3 * (S.toDomSeq).sc z) ≤ (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
      have h16 : (0 : ℝ) ≤ 16 * S.L * Csc T N := by positivity
      calc 16 * (T.L : ℝ) * Csc T N * ((T.L : ℝ) ^ (3 * (S.toDomSeq).sc z) * Λ +
            (T.L : ℝ) ^ (2 * (S.toDomSeq).sc z) * 0)
          = 16 * (S.L : ℝ) * Csc T N * ((S.L : ℝ) ^ (3 * (S.toDomSeq).sc z) * Λ) := by ring
        _ ≤ 16 * (S.L : ℝ) * Csc T N * (((S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y)) * Λ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hΛ) h16
        _ = _ := by ring
    have hphi : phiY T δ z y = δ * T.dF y z := rfl
    rw [hphi]
    calc QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y) * (Real.exp (-(δ * T.dF y z)) * M0 T (Csc T N) z Λ 0)
        ≤ QDF T N δ α₁ β m1 m2 Zβ Zi ((S.toDomSeq).sc y) * (Real.exp (-(δ * T.dF y z)) *
          (16 * S.L * Csc T N * (S.L : ℝ) ^ 6 * (S.L : ℝ) ^ (3 * (S.toDomSeq).sc y) * Λ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM0 (Real.exp_pos _).le) hK0
      _ = _ := by ring

end WalkLocal
end CoreLean

end
