/-
`lem:walk-units`(ii) of BALABAN_CORE.tex, the first Hölder bound, in the frame of `ScalarHyp` (trivial transports, the
scale `k`): `‖ζ𝒟Fλ‖^{(k)}_β` for a difference `𝒟` of either kind, from `𝒟(hv) = h^𝒟𝒟v + (∂_𝒟h)v` (`Dd_hmul`), the
Hölder bounds of `𝒟v` (`holder_grad`, `holder_Dbw`) and of `v` (`holder_val`) for `v = G'(hλ)`, with the cut-offs
`ζh^𝒟` and `ζ∂_𝒟h`, whose moduli are those of `ζ` up to `m₁a_j`.

* `holderNorm_add_le'`: the norm of a sum;
* `Khv`, `Khg_le_Khb`: the constants;
* `holder_DF`.
-/
module

public import CoreLean.WalkUnitsL2DD
public import CoreLean.SFHolderBw
public import CoreLean.SFHolderGrad

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The Hölder norm of a sum.** -/
lemma holderNorm_add_le' {n : ℕ} [NeZero n] {L k : ℕ} {U : Config N n} {β : ℝ} (f g : Site n → Mat) :
    Transports.holderNorm L k U β (fun (_ : Unit) x => f x + g x) ≤
      Transports.holderNorm L k U β (fun (_ : Unit) => f) + Transports.holderNorm L k U β (fun (_ : Unit) => g) := by
  refine (Transports.holderNorm_le_iff (add_nonneg Transports.holderNorm_nonneg
    Transports.holderNorm_nonneg)).2 fun c x x' γ hne hd hγ => ?_
  have h1 := Transports.le_holderNorm (U := U) (β := β) (f := fun (_ : Unit) => f) () hne hd hγ
  have h2 := Transports.le_holderNorm (U := U) (β := β) (f := fun (_ : Unit) => g) () hne hd hγ
  have e : Ad (U.hol γ) (f x' + g x') - (f x + g x) = (Ad (U.hol γ) (f x') - f x) + (Ad (U.hol γ) (g x') - g x) := by
    rw [Ad_add]; abel
  show ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) * ‖Ad (U.hol γ) (f x' + g x') - (f x + g x)‖ ≤ _
  rw [e]
  have hr : 0 ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) := by positivity
  calc _ ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ k) ^ (-β) * (‖Ad (U.hol γ) (f x') - f x‖ + ‖Ad (U.hol γ) (g x') - g x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hr
    _ = _ := by ring
    _ ≤ _ := add_le_add h1 h2

/-- The constant of the Hölder bound of `v` (`holder_val`), without the factor `a_j^{-1}e^{-φ(y)}M₀`. -/
def Khv (S : SeqDom) (N : ℕ) (δ Cs CN β : ℝ) : ℝ :=
  Real.sqrt N * (2 * (C2 S δ Cs CN * S.L * Real.exp (8 * S.L * δ)) + Ksfb CN β * CTh S δ Cs +
    2 * S.L * (C2 S δ Cs CN * S.L * Real.exp (8 * S.L * δ)))

lemma d1_add_add {n : ℕ} [NeZero n] (x x' e : Site n) : Blocks.d1 (x + e) (x' + e) = Blocks.d1 x x' := by
  unfold Blocks.d1; simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- `d ≤ a(d/a)^β` for `0 ≤ d ≤ a`, `0 < β ≤ 1`. -/
lemma le_mul_rpow_div {d a β : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hda : d ≤ a) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    d ≤ a * (d / a) ^ β := by
  have h1 : d / a ≤ (d / a) ^ β :=
    LocalLaplacian.rpow_ge_self (div_nonneg hd ha.le) ((div_le_one ha).2 hda) hβ0 hβ1
  calc d = a * (d / a) := by field_simp
    _ ≤ a * (d / a) ^ β := mul_le_mul_of_nonneg_left h1 ha.le

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}
/-- **`lem:walk-units`(ii), `‖ζ𝒟Fλ‖^{(k)}_β`**, in the frame, either kind: with `M₀ = M₀(y', Λ, 0)`,
`‖ζ𝒟Fλ‖^{(k)}_β ≤ (a_k/a_j)^β((Z_β + Z_∞m₁a_j + Z_∞)K_{hb}a_j^{-2} + (Z_βm₁ + 2Z_∞m₁a_j + Z_∞m₁)K_{hv}a_j^{-1})
e^{-φ(y)}M₀`. -/
theorem holder_DF {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hhl : ∀ x x', |h x - h x'| ≤ m1 * Blocks.d1 x x') (b : Bool) (κ : Fin 4)
    {y y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq) {lam : Site (SequenceAverages.N0 T) → Mat}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0)
    (hbd : ∀ x', hs (lam x') ≤ Λ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ζ : Site (SequenceAverages.N0 T) → ℝ)
    {Zβ Zi : ℝ} (hZβ : 0 ≤ Zβ) (hZi : 0 ≤ Zi)
    (hζs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ x = 0) (hζb : ∀ x, |ζ x| ≤ Zi)
    (hζm : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y →
      |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β)
    {kk : ℕ} (hjk : (T.toDomSeq).sc y ≤ kk) :
    Transports.holderNorm T.L kk SmallPlaquettes.triv β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h lam) x) ≤
      ((T.L : ℝ) ^ kk / (T.L : ℝ) ^ (T.toDomSeq).sc y) ^ β *
        (((Zβ + Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi) *
              (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ ^ 2) +
            (Zβ * m1 + 2 * Zi * m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y + Zi * m1) *
              (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹)) *
          Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0) := by
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  set aj := (T.L : ℝ) ^ (T.toDomSeq).sc y
  have haj : 0 < aj := by positivity
  set s : Site (SequenceAverages.N0 T) := sh b κ
  have hfs : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y' ≤ (dinf x y' : ℝ) → hmul h lam x = 0 := fun x hx => by
    have : x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' := fun hm => absurd (dinf_lt_of_blk T hm) (not_lt.2 hx)
    simp only [hmul, hsupp x this, smul_zero]
  have Hb := H.sfbHyp hy' (f := hmul h lam) (g := 0) (F := Λ) (G := 0) hΛ le_rfl hfs (fun μ x _ => rfl)
    (fun x => (hs_hmul_le h hh1 lam x).trans (hbd x)) (fun μ x => by simp [hs, hs2, ntr])
  set v := Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam)
  have ev : Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam + Ds1L a1 (cfgX X) 0) = v := by rw [map_zero, add_zero]
  -- the cut-offs
  set ζ1 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * h (x + s)
  set ζ2 : Site (SequenceAverages.N0 T) → ℝ := fun x => ζ x * (h (x + s) - h x)
  have hsplit : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b (cfgX X) κ (FL T (cfgX X) W ΩD h lam) x) =
      (fun (_ : Unit) x => ((ζ1 x : ℝ) : ℂ) • Dd b (cfgX X) κ v x + ((ζ2 x : ℝ) : ℂ) • v x) := by
    funext _ x
    rw [FL_apply, Dd_hmul]
    simp only [ζ1, ζ2]
    push_cast
    module
  rw [hsplit]
  refine (holderNorm_add_le' _ _).trans ?_
  -- the hypotheses on the cut-offs
  have hζ1s : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ1 x = 0 := fun x hx => by
    simp only [ζ1, hζs x hx, zero_mul]
  have hζ2s : ∀ x, (T.L : ℝ) ^ (T.toDomSeq).sc y ≤ (dinf x y : ℝ) → ζ2 x = 0 := fun x hx => by
    simp only [ζ2, hζs x hx, zero_mul]
  have hζ1b : ∀ x, |ζ1 x| ≤ Zi := fun x => by
    simp only [ζ1]; rw [abs_mul]
    nlinarith [hζb x, hh1 (x + s), abs_nonneg (ζ x), abs_nonneg (h (x + s))]
  have hζ2b : ∀ x, |ζ2 x| ≤ Zi * m1 := fun x => by
    simp only [ζ2]; rw [abs_mul]
    exact mul_le_mul (hζb x) (hm1_sh h hm1 b κ x) (abs_nonneg _) hZi
  have hdβ : ∀ x x' : Site (SequenceAverages.N0 T), (Blocks.d1 x x' : ℝ) ≤ aj →
      (Blocks.d1 x x' : ℝ) ≤ aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd =>
    le_mul_rpow_div (Nat.cast_nonneg _) haj hd hβ0 hβ1.le
  have hζ1m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ1 x - ζ1 x'| ≤ (Zβ + Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
    simp only [ζ1]
    have e : ζ x * h (x + s) - ζ x' * h (x' + s) = (ζ x - ζ x') * h (x + s) + ζ x' * (h (x + s) - h (x' + s)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |ζ x - ζ x'| * |h (x + s)| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / aj) ^ β :=
      (mul_le_of_le_one_right (abs_nonneg _) (hh1 _)).trans (hζm x x' hd)
    have h2 : |ζ x'| * |h (x + s) - h (x' + s)| ≤ Zi * (m1 * (aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β)) := by
      have hl := hhl (x + s) (x' + s)
      rw [d1_add_add] at hl
      exact mul_le_mul (hζb x') (hl.trans (mul_le_mul_of_nonneg_left (hdβ x x' hd) hm10)) (abs_nonneg _) hZi
    nlinarith
  have hζ2m : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aj →
      |ζ2 x - ζ2 x'| ≤ (Zβ * m1 + 2 * Zi * m1 * aj) * ((Blocks.d1 x x' : ℝ) / aj) ^ β := fun x x' hd => by
    simp only [ζ2]
    have e : ζ x * (h (x + s) - h x) - ζ x' * (h (x' + s) - h x') =
        (ζ x - ζ x') * (h (x + s) - h x) + ζ x' * ((h (x + s) - h (x' + s)) - (h x - h x')) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |ζ x - ζ x'| * |h (x + s) - h x| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / aj) ^ β * m1 :=
      mul_le_mul (hζm x x' hd) (hm1_sh h hm1 b κ x) (abs_nonneg _) (by positivity)
    have hl1 := hhl (x + s) (x' + s)
    rw [d1_add_add] at hl1
    have hl2 := hhl x x'
    have h2 : |ζ x'| * |(h (x + s) - h (x' + s)) - (h x - h x')| ≤
        Zi * (2 * m1 * (aj * ((Blocks.d1 x x' : ℝ) / aj) ^ β)) := by
      refine mul_le_mul (hζb x') ?_ (abs_nonneg _) hZi
      refine (abs_sub _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (hdβ x x' hd) hm10
      linarith
    nlinarith
  -- the two Hölder bounds
  have hr0 : 0 ≤ ((T.L : ℝ) ^ kk / aj) ^ β := by positivity
  have hE := Real.exp_pos (-phiY T δ y' y)
  have hM0 := Hb.M0_nonneg
  have hKb : 0 ≤ Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β := by
    unfold Khb Cd C2 Ksfb CTh CF Ksf
    have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; have := H.hα0
    have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
    have : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    have : 0 ≤ Csc T N := by unfold Csc; positivity
    positivity
  have b2 := Hb.holder_val hβ0 hβ1 0 ζ2 (by positivity) (by positivity) hζ2s hζ2b hζ2m hjk
  simp only [ev] at b2
  have b2' : Transports.holderNorm T.L kk SmallPlaquettes.triv β (fun (_ : Unit) x => ((ζ2 x : ℝ) : ℂ) • v x) ≤
      ((T.L : ℝ) ^ kk / aj) ^ β * ((Zβ * m1 + 2 * Zi * m1 * aj + Zi * m1) *
        (Khv T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) β * aj⁻¹ * Real.exp (-phiY T δ y' y) *
          M0 T (Csc T N) y' Λ 0)) := by
    refine b2.trans (le_of_eq ?_)
    unfold Khv
    ring
  have b1 : Transports.holderNorm T.L kk SmallPlaquettes.triv β
      (fun (_ : Unit) x => ((ζ1 x : ℝ) : ℂ) • Dd b (cfgX X) κ v x) ≤
      ((T.L : ℝ) ^ kk / aj) ^ β * ((Zβ + Zi * m1 * aj + Zi) *
        (Khb T N δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β * (aj⁻¹ ^ 2 * Real.exp (-phiY T δ y' y) *
          M0 T (Csc T N) y' Λ 0))) := by
    cases b
    · have h1 := Hb.holder_Dbw (fun k μ x => rfl) hβ0 hβ1 0 κ ζ1 (by positivity) hZi hζ1s hζ1b hζ1m hjk
      simp only [ev] at h1
      exact h1
    · have h1 := Hb.holder_grad (fun k μ x => rfl) hβ0 hβ1 0 κ ζ1 (by positivity) hZi hζ1s hζ1b hζ1m hjk
      simp only [ev] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hr0)
      have hN0 : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
      have hα0 := H.hα0
      have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
      have hc1 : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
      have hCd : 0 ≤ Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
        unfold Cd Ksfb CTh CF; have := KH_ge (1 / 2) (by norm_num); have := KD_ge (1 / 2) (by norm_num) (by norm_num)
        positivity
      have hC2 : 0 ≤ C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by unfold C2 Ksf CTh CF; positivity
      have hKs : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β := by
        unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; positivity
      have hCTh : 0 ≤ CTh T δ (Csc T N) := by unfold CTh CF; positivity
      have he8 := Real.exp_pos (8 * T.L * δ)
      have hX : 0 ≤ aj⁻¹ ^ 2 * Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0 := by positivity
      unfold Khb
      have hA : 0 ≤ (Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
          C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ) := by positivity
      have hB : 0 ≤ Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
          16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ) := by positivity
      have hα8 : 0 ≤ 8 * α₁ * (T.L : ℝ) ^ 2 := by positivity
      have key : 2 * (Real.sqrt N * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
            C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * ((T.L : ℝ) ^ 2 * aj⁻¹ ^ 2) *
            (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0)) +
          (Real.sqrt N * ((Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
            16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ)) *
            aj⁻¹ ^ 2 * Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0) +
          2 * T.L * (Real.sqrt N * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
            C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * ((T.L : ℝ) ^ 2 * aj⁻¹ ^ 2) *
            (Real.exp (8 * T.L * δ) * Real.exp (-phiY T δ y' y)) * M0 T (Csc T N) y' Λ 0))) =
          Real.sqrt N * ((2 + 2 * T.L) * ((Cd T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + 24 * α₁ * (T.L : ℝ) ^ 2 *
            C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (T.L : ℝ) ^ 2 * Real.exp (8 * T.L * δ)) +
            (Ksfb (4 * N * (T.L : ℝ) ^ 4) β * CTh T δ (Csc T N) * (1 + 6 * α₁ * T.L) +
            16 * α₁ * (T.L : ℝ) ^ 4 * C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (8 * T.L * δ))) *
            (aj⁻¹ ^ 2 * Real.exp (-phiY T δ y' y) * M0 T (Csc T N) y' Λ 0) := by ring
      rw [key]
      refine mul_le_mul_of_nonneg_right ?_ hX
      refine mul_le_mul_of_nonneg_left ?_ hN0
      nlinarith
  calc _ ≤ _ := add_le_add b1 b2'
    _ = _ := by ring

end Frame

end WalkLocal
end CoreLean

end
