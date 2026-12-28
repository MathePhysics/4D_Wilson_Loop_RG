module

public import CoreLean.PresLie
public import CoreLean.LGCon
public import CoreLean.LGInt
public import CoreLean.SRAsm

@[expose] public section

/-! # `lem:logarithm-walks`: the family of `log(Γ_S(𝐔, 𝐉)/γ_r)`

`log_core`: with the families of `square_root_core`, the terms `-1_S(∫_0^{γ_r}𝒦(x)_j dx)1_S` (the family of
`(x + Γ)^{-1}` of `lem:unit-second-entry`(iii), constants `(2γ_rC^U_inv, 0, δ_I)`) and `-1_S(e_λ^{-1}T_λ)1_S`, with
`(T_λ)` the family at `s₀ = 1/γ_r` of `log_large_core` (constants `(γ_r^{-1}C'_log, 0, ⅛δ_I)`), form a family with
the constants `(C_log, 0, ⅛δ_I)`, `C_log = 2γ_rC^U_inv + γ_r^{-1}C'_log`, whose outputs vanish off `S` and which reads
its inputs on `S`. The second part is the integral `-∫_{γ_r}^∞((x + Γ)^{-1} - x^{-1})dx`: with `s = 1/x` its integrand
is `s^{-1}((1_S + sΓ)^{-1} - 1_S)`, whose terms are `s^{-1}(sγ_r)^{e_λ}T_λ`, and `∫_0^{s₀}s^{-1}(sγ_r)^e ds = 1/e`.
At an admissible quadruple at which `Γ` is symmetric and positive definite on the `𝔤`-valued functions on `S`, the
family is an expansion of an operator `Lg = 1_S Lg 1_S` which preserves these functions and on every eigenvector of
`Γ` with eigenvalue `λ > 0` is `log(λ/γ_r)`: by eq:logarithm-resolvent,
`-∫_0^{γ_r}(x + λ)^{-1}dx + ∫_0^{1/γ_r}λ(1 + sλ)^{-1}ds = -log((γ_r + λ)/λ) + log(1 + λ/γ_r) = log(λ/γ_r)`.
Since the eigenvectors span these functions, `Lg` is the logarithm of the spectral decomposition of `Γ/γ_r` there.
-/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "E" => (LBond S → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

include hG in
/-- **`lem:logarithm-walks`** on one walk sequence (see the module documentation). -/
theorem log_core (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hloc : IsLocalDomains G 𝔔) {CU δU CIγ δI γr CinvU : ℝ}
    (hCU : 0 ≤ CU) (hCI : 0 ≤ CIγ) (hδI : 0 < δI) (hIU : δI ≤ δU / 2) (hγ : 1 ≤ γr)
    (hγr : 2 * (S.toContSeq).c1 (1 / 2) (δU / 2) * countN2 S.L RW * CU ≤ γr)
    (hθ : (S.toContSeq).c1 (1 / 2) (δI / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) δI * countN2 S.L RW * CIγ * (1 + 2 * CU)) ≤ 1 / 2)
    (hr : (S.toContSeq).r1 (1 / 4) (δI / 4) ≤ RM) (Sset : Set (LBond S))
    (hSD : ∀ c ∈ Sset, S.ef (cm c) ∈ ΩD)
    {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ} {Γf : I → Quad S N → E →L[ℂ] E}
    (hΓ : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b Γf)
    {I' : Type} {ω' : I' → RWalk hD RW} {b' : I' → ℝ} {Γ'f : I' → Quad S N → E →L[ℂ] E}
    (hΓ' : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CIγ 0 δI ω' b' Γ'f)
    {J₁ : Type} {ω₁ : J₁ → RWalk hD RW} {b₁ : J₁ → ℝ} {K₁ : ℝ → J₁ → Quad S N → E →L[ℂ] E}
    (hK₁ : ∀ x ∈ Icc (0 : ℝ) γr, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (2 * CinvU) 0 δI ω₁ b₁ (K₁ x))
    (hc₁ : ∀ j Φ, ContinuousOn (fun x => K₁ x j Φ) (Icc 0 γr))
    (hΓl : ∀ ι Φ, PresLie G (Γf ι Φ)) (hΓ'l : ∀ κ Φ, PresLie G (Γ'f κ Φ))
    (hK₁l : ∀ x ∈ Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K₁ x j Φ)) :
    let ωS := Sum.elim ω₁ (lgL hD ω ω')
    let Klog := fun (l : J₁ ⊕ lgIdx hD ω ω') (Φ : Quad S N) => (restrBonds Sset).comp
      ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁ x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE hD ω ω' l : ℝ) : ℂ) • lgT0 hD Sset ω Γf ω' Γ'f (1 / γr) l Φ)) l Φ).comp
        (restrBonds Sset))
    ∃ bS : J₁ ⊕ lgIdx hD ω ω' → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔
        (2 * γr * CinvU + γr⁻¹ * (2 * CU + 2 * (1 + 2 * CU) * (S.toContSeq).c1 (1 / 4) (δI / 4) *
          countN2 S.L RW * ((S.toContSeq).c1 (1 / 4) δI * countN2 S.L RW * CIγ * (1 + 2 * CU))))
        0 (δI / 8) ωS bS Klog ∧
      (∀ l Φ, PresLie G (Klog l Φ)) ∧
      (∀ l Φ, (restrBonds Sset).comp (Klog l Φ) = Klog l Φ ∧ (Klog l Φ).comp (restrBonds Sset) = Klog l Φ) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
      ∀ (Γ0 Γ : E →L[ℂ] E), (restrBonds Sset).comp Γ0 = Γ0 → Γ0.comp (restrBonds Sset) = Γ0 →
        (restrBonds Sset).comp Γ = Γ → Γ.comp (restrBonds Sset) = Γ →
        (∀ ν c, Γ0 ν c ∈ G.lieC) → (∀ ν c, Γ ν c ∈ G.lieC) →
        IsWalkExpansion Γf Φ Γ0 → IsWalkExpansion Γ'f Φ (Γ - Γ0) →
        (∀ x ∈ Icc (0 : ℝ) γr, ∃ Inv : E →L[ℂ] E, Inv = (restrBonds Sset).comp (Inv.comp (restrBonds Sset)) ∧
          (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
            ((x : ℂ) • restrBonds (N := N) Sset + Γ) (Inv μ) = restrBonds Sset μ ∧
            Inv (((x : ℂ) • restrBonds (N := N) Sset + Γ) μ) = restrBonds Sset μ) ∧
          IsWalkExpansion (K₁ x) Φ Inv) →
        (∀ μ ∈ realOn hG Sset, ∀ c, Γ μ c ∈ G.lie) →
        (∀ μ ∈ realOn hG Sset, ∀ ν ∈ realOn hG Sset, formB (Γ μ) ν = formB μ (Γ ν)) →
        (∀ μ ∈ realOn hG Sset, μ ≠ 0 → 0 < formB (Γ μ) μ) →
        ∃ Lg : E →L[ℂ] E, Lg = (restrBonds Sset).comp (Lg.comp (restrBonds Sset)) ∧ IsWalkExpansion Klog Φ Lg ∧
          (∀ μ ∈ realOn hG Sset, Lg μ ∈ realOn hG Sset) ∧
          ∀ v ∈ realOn hG Sset, ∀ l : ℝ, 0 < l → Γ v = (l : ℂ) • v →
            Lg v = ((Real.log (l / γr) : ℝ) : ℂ) • v := by
  intro ωSx Klogx
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dk0 : ∀ U (f : E) y, 0 ≤ (dataKind S).blk U f y := dk.nonneg
  have hγ0 : 0 < γr := by linarith
  have hδ8 : 0 ≤ δI / 8 := by positivity
  have hact : ∀ u (g : E), (dataKind S).act u (-g) = -(dataKind S).act u g := fun u g => by
    funext c
    simp [dataKind, Ad]
  obtain ⟨bL, hex1, hT₀l, hT₀, hT₀e⟩ :=
    log_large_core hG h28 hsep hRM hCU hCI hδI hIU hγ hγr hθ hr Sset hSD hΓ hΓ' hΓl hΓ'l
  let ωL := lgL hD ω ω'
  let T₀ := lgT0 hD Sset ω Γf ω' Γ'f (1 / γr)
  let ex := lgE hD ω ω'
  obtain ⟨b₁', hS⟩ := plain_family (hD := hD) hRM hloc (a := γr) hγ0.le hδI.le hK₁ hc₁
  have hSn := hS.neg_of_blockNorm dk hact
  have hc_ex : ∀ l, ‖(((1 : ℝ) / ex l : ℝ) : ℂ)‖ ≤ 1 := fun l => by
    have h1 : (1 : ℝ) ≤ ex l := by exact_mod_cast hex1 l
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).2 h1
  have hL := (hT₀.smul_terms dk dataKind_act_smul (fun l => (((1 : ℝ) / ex l : ℝ) : ℂ)) zero_le_one
    hc_ex).neg_of_blockNorm dk hact
  have hU := (hSn.mono_rate dk0 (by linarith : δI / 8 ≤ δI)).sumElim hL
  have hfin := isWalkFamily_restr Sset hU
  have hRR : (restrBonds (N := N) Sset).comp (restrBonds Sset) = restrBonds Sset := CoreLean.WalkFamilies.restr_idem Sset
  have hRf : ∀ f, restrBonds (N := N) Sset (restrBonds Sset f) = restrBonds Sset f := fun f => by
    rw [← ContinuousLinearMap.comp_apply, hRR]
  refine ⟨Sum.elim b₁' (fun l => 1 * bL l), hfin.mono_const (le_of_eq ?_), ?_,
    fun l Φ => ⟨?_, ?_⟩, ?_⟩
  · ring
  · -- the terms are operators of data
    rintro (j | l) Φ
    · refine presLie_comp (presLie_restrBonds Sset) (presLie_comp (presLie_neg hG ?_) (presLie_restrBonds Sset))
      exact presLie_integral hG (fun x hx => hK₁l x (Ioc_subset_Icc_self hx) j Φ)
        (((hc₁ j Φ).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    · exact presLie_comp (presLie_restrBonds Sset)
        (presLie_comp (presLie_neg hG (presLie_smul hG (hT₀l l Φ) _)) (presLie_restrBonds Sset))
  · rw [← ContinuousLinearMap.comp_assoc, hRR]
  · simp only [Klogx, ContinuousLinearMap.comp_assoc, hRR]
  intro Φ hΦ Γ0 Γ hR0l hR0r hRl hRr hL0 hL' hΓe hΓ'e hsm hΓreal hΓsymm hΓpos
  obtain ⟨-, hexpand⟩ := expansion_tsum hRM hδ8 hfin hΦ
  set R := restrBonds (N := N) Sset with hRdef
  set Lg := ∑' l, R.comp ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁ x j Φ)
    (fun l Φ => -((((1 : ℝ) / ex l : ℝ) : ℂ) • T₀ l Φ)) l Φ).comp R) with hLgdef
  have hLgR : ∀ f, Lg (R f) = Lg f := fun f => by
    have h := hexpand (R f)
    simp only [ContinuousLinearMap.comp_apply, hRf] at h
    have h' := hexpand f
    simp only [ContinuousLinearMap.comp_apply] at h'
    exact h.unique h'
  have hRLg : ∀ f, R (Lg f) = Lg f := fun f => by
    have h := (hexpand f).mapL R
    simp only [ContinuousLinearMap.comp_apply, hRf] at h
    have h' := hexpand f
    simp only [ContinuousLinearMap.comp_apply] at h'
    exact h.unique h'
  have hLgRR : Lg = R.comp (Lg.comp R) := by
    ext1 f
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hLgR, hRLg]
  -- `Γ - Γ⁰`
  have hRJl : R.comp (Γ - Γ0) = Γ - Γ0 := by rw [ContinuousLinearMap.comp_sub, hRl, hR0l]
  have hRJr : (Γ - Γ0).comp R = Γ - Γ0 := by rw [ContinuousLinearMap.sub_comp, hRr, hR0r]
  have hLJ : ∀ ν c, (Γ - Γ0) ν c ∈ G.lieC := fun ν c => by
    rw [sub_apply, Pi.sub_apply]
    exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).sub_mem ((G.mem_lieCSubmodule hG).2 (hL' ν c))
      ((G.mem_lieCSubmodule hG).2 (hL0 ν c)))
  have hΓJ : Γ0 + (Γ - Γ0) = Γ := by abel
  obtain ⟨M, hM0, hMb⟩ := dataKind_norm_le (G := G) (𝔔 := 𝔔) (ω := ωL) hRM 0
  -- the eigenvectors
  have heig : ∀ v ∈ realOn hG Sset, ∀ l : ℝ, 0 < l → Γ v = (l : ℂ) • v →
      Lg v = ((Real.log (l / γr) : ℝ) : ℂ) • v := by
    intro v hv l hl hΓv
    have hRv : R v = v := hv.1
    have hvC : ∀ (t : ℝ) c, (((t : ℝ) : ℂ) • v) c ∈ G.lieC := fun t c => by
      rw [Pi.smul_apply]
      exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem _
        ((G.mem_lieCSubmodule hG).2 (G.lie_subset_lieC (hv.2 c))))
    -- the small `x`
    have hsmall : ∀ x ∈ Ioc (0 : ℝ) γr, HasSum (fun j => K₁ x j Φ v) (((1 / (x + l) : ℝ) : ℂ) • v) := by
      intro x hx
      obtain ⟨Inv, -, hInv, hexp⟩ := hsm x (Ioc_subset_Icc_self hx)
      have hA : ((x : ℂ) • R + Γ) v = ((x + l : ℝ) : ℂ) • v := by
        rw [add_apply, smul_apply, hRv, hΓv, ← add_smul, Complex.ofReal_add]
      have h := resolvent_eigen (add_pos hx.1 hl).ne' hA hRv ((hInv _ (hvC (1 / (x + l)))).2.2)
      rw [← h]
      exact hexp v
    have h1 := eigen_part_plain (hD := hD) (𝔔 := 𝔔) hRM hγ0.le hδI.le hK₁ hc₁ hΦ hsmall
    have h1R := h1.neg.mapL R
    rw [map_neg, map_smul, hRv] at h1R
    -- the large `x`: `s = 1/x`
    have hlarge : ∀ s ∈ Ioc (0 : ℝ) (1 / γr), HasSum (fun k => (((s⁻¹ * (s * γr) ^ ex k : ℝ) : ℂ) • T₀ k Φ v))
        (((s⁻¹ * (1 / (1 + s * l) - 1) : ℝ) : ℂ) • v) := by
      intro s hs
      obtain ⟨Inv, -, hInv, hsum⟩ := hT₀e s (Ioc_subset_Icc_self hs) Φ hΦ Γ0 (Γ - Γ0) hR0l hR0r hRJl hRJr
        hL0 hLJ hΓe hΓ'e
      have hA : (R + (s : ℂ) • (Γ0 + (Γ - Γ0))) v = ((1 + s * l : ℝ) : ℂ) • v := by
        rw [hΓJ, add_apply, smul_apply, hRv, hΓv, smul_smul,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, add_smul, one_smul]
      have hsl : 0 < 1 + s * l := by nlinarith [hs.1]
      have hIv := resolvent_eigen hsl.ne' hA hRv ((hInv _ (hvC (1 / (1 + s * l)))).2.2)
      have h := (hsum v).const_smul (((s⁻¹ : ℝ) : ℂ))
      rw [sub_apply, hIv, hRv] at h
      convert h using 1
      · funext k
        rw [smul_smul, ← Complex.ofReal_mul]
      · push_cast
        module
    have hcoef : ∀ s ∈ Ioc (0 : ℝ) (1 / γr), ∀ k, ‖(((s⁻¹ * (s * γr) ^ ex k : ℝ) : ℂ))‖ ≤ γr := by
      intro s hs k
      obtain ⟨n, hn⟩ : ∃ n, ex k = n + 1 := ⟨ex k - 1, by have : 1 ≤ ex k := hex1 k; omega⟩
      have hs0 := hs.1
      have hsγ0 : 0 ≤ s * γr := by positivity
      have hsγ1 : s * γr ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hs.2 hγ0.le
        rwa [one_div_mul_cancel hγ0.ne'] at this
      have e : s⁻¹ * (s * γr) ^ ex k = γr * (s * γr) ^ n := by
        rw [hn]
        field_simp
        ring
      rw [Complex.norm_real, e, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hγ0.le (pow_le_one₀ hsγ0 hsγ1)
    have hcont : ∀ k, ContinuousOn (fun s : ℝ => (((s⁻¹ * (s * γr) ^ ex k : ℝ) : ℂ) • T₀ k Φ v))
        (Ioc 0 (1 / γr)) := fun k =>
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_inv₀.mono fun s (hs : s ∈ Ioc (0 : ℝ) (1 / γr)) => (ne_of_gt hs.1)).mul
        ((continuousOn_id.mul continuousOn_const).pow _))).smul continuousOn_const
    have hint1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) (1 / γr))) :=
      integrableOn_const (measure_Ioc_lt_top.ne)
    have h2 := SRSum.hasSum_integral_of_summable_bound (μ := volume.restrict (Ioc (0 : ℝ) (1 / γr)))
      (G := fun s k => (((s⁻¹ * (s * γr) ^ ex k : ℝ) : ℂ) • T₀ k Φ v))
      (T := fun s => (((s⁻¹ * (1 / (1 + s * l) - 1) : ℝ) : ℂ) • v))
      (b := fun k => γr * (M * bL k * ‖v‖)) (w := fun _ => 1)
      ((((summable_numbers hT₀).mul_left M).mul_right ‖v‖).mul_left γr) hint1
      (fun k => (hcont k).aestronglyMeasurable measurableSet_Ioc)
      (by
        filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) (1 / γr)) measurableSet_Ioc] with s hs k
        rw [one_mul, norm_smul]
        refine mul_le_mul (hcoef s hs k) ?_ (norm_nonneg _) hγ0.le
        exact ((T₀ k Φ).le_opNorm v).trans (mul_le_mul_of_nonneg_right
          (hMb hT₀ hδ8 k Φ (hΦ.mono (Set.subset_univ _))) (norm_nonneg v)))
      (by
        filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) (1 / γr)) measurableSet_Ioc] with s hs
        exact hlarge s hs)
    have hGint : ∀ k, ∫ s in Ioc 0 (1 / γr), (((s⁻¹ * (s * γr) ^ ex k : ℝ) : ℂ) • T₀ k Φ v) =
        (((1 : ℝ) / ex k : ℝ) : ℂ) • T₀ k Φ v := fun k => by
      rw [integral_smul_const, integral_complex_ofReal, integral_scaled_pow hγ0 (hex1 k)]
    have hTint : ∫ s in Ioc 0 (1 / γr), (((s⁻¹ * (1 / (1 + s * l) - 1) : ℝ) : ℂ) • v) =
        ((-Real.log (1 + 1 / γr * l) : ℝ) : ℂ) • v := by
      rw [integral_smul_const, integral_complex_ofReal]
      congr 2
      have e : ∫ s in Ioc 0 (1 / γr), s⁻¹ * (1 / (1 + s * l) - 1) =
          ∫ s in Ioc 0 (1 / γr), -(l / (1 + s * l)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hs0 : s ≠ 0 := hs.1.ne'
        have hsl : 1 + s * l ≠ 0 := by nlinarith [hs.1]
        field_simp
        ring
      rw [e, integral_neg, ← intervalIntegral.integral_of_le (by positivity),
        integral_log_large hl (by positivity)]
    simp only [hGint] at h2
    rw [hTint] at h2
    have h2R := h2.neg.mapL R
    rw [map_neg, map_smul, hRv] at h2R
    -- the sum
    have hcomb := HasSum.sum (f := fun k => R ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁ x j Φ)
      (fun l Φ => -((((1 : ℝ) / ex l : ℝ) : ℂ) • T₀ l Φ)) k Φ) (R v)))
      (a := -(((∫ x in Ioc 0 γr, 1 / (x + l) : ℝ) : ℂ) • v))
      (b := -(((-Real.log (1 + 1 / γr * l) : ℝ) : ℂ) • v)) (by
        rw [hRv]
        convert h1R using 1
        funext j
        simp only [Function.comp_apply, Sum.elim_inl, neg_apply, map_neg]) (by
        rw [hRv]
        convert h2R using 1
        funext k
        simp only [Function.comp_apply, Sum.elim_inr, neg_apply, map_neg, smul_apply])
    have hLgv := (hexpand v).unique hcomb
    rw [hLgv, ← neg_smul, ← neg_smul, ← add_smul]
    congr 1
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add]
    congr 1
    rw [← intervalIntegral.integral_of_le hγ0.le, integral_inv_add hl hγ0.le]
    have h3 : 1 + 1 / γr * l = (γr + l) / γr := by field_simp
    rw [h3, Real.log_div (by linarith) hγ0.ne', Real.log_div hl.ne' hγ0.ne']
    ring
  -- the real subspace
  have smulE : ∀ (r : ℝ) (w : E), r • w = ((r : ℝ) : ℂ) • w := fun r w =>
    RCLike.real_smul_eq_coe_smul (K := ℂ) r w
  set V := realOn hG Sset with hVdef
  have hΓV : ∀ μ ∈ V, Γ μ ∈ V := fun μ hμ =>
    ⟨by rw [← ContinuousLinearMap.comp_apply, hRl], hΓreal μ hμ⟩
  let T := restrictReal V Γ hΓV
  let B := formBL V
  have hBs : ∀ u v : V, B u v = B v u := fun u v => formB_symm _ _
  have hBp : ∀ v : V, v ≠ 0 → 0 < B v v := fun v hv => formB_self_pos fun h => hv (Subtype.ext h)
  have hT : ∀ u v : V, B (T u) v = B u (T v) := fun u v => hΓsymm u u.2 v v.2
  have hTp : ∀ v : V, v ≠ 0 → 0 < B (T v) v := fun v hv => hΓpos v v.2 fun h => hv (Subtype.ext h)
  have hcoe : ∀ (v : V) (l : ℝ), T v = l • v → Γ (v : E) = (l : ℂ) • (v : E) := fun v l h => by
    have := congrArg Subtype.val h
    rw [Submodule.coe_smul, smulE] at this
    exact this
  obtain ⟨n, e, lam, he, heB⟩ := SRSpec.exists_eigenbasis_of_form B hBs hBp T hT
  have hlam : ∀ i, 0 < lam i := fun i => by
    have h := hTp (e i) (e.ne_zero i)
    rw [he i, map_smul, LinearMap.smul_apply, smul_eq_mul, heB i i] at h
    simpa using h
  have hLgV : ∀ μ ∈ V, Lg μ ∈ V := by
    intro μ hμ
    have hμe : μ = ∑ i, (e.repr ⟨μ, hμ⟩ i) • (e i : E) := by
      have := congrArg Subtype.val (e.sum_repr ⟨μ, hμ⟩)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hμe, map_sum]
    refine V.sum_mem fun i _ => ?_
    rw [ContinuousLinearMap.map_smul_of_tower, heig _ (e i).2 _ (hlam i) (hcoe _ _ (he i)), ← smulE]
    exact V.smul_mem _ (V.smul_mem _ (e i).2)
  exact ⟨Lg, hLgRR, hexpand, hLgV, heig⟩

end WalkFamilies
end CoreLean

end
