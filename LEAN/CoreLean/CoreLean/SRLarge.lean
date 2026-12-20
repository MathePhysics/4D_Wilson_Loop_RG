import CoreLean.SRNeu
import CoreLean.SRCore
import CoreLean.UnitInverseIV8

/-! # `lem:square-root-walks`: the family of `(1_S + sΓ_S(𝐔, 𝐉))^{-1}` for `s ∈ [0, 1/γ_r]`

After the substitution `s = 1/x`, the resolvents `(x + Γ)^{-1}` for `x ≥ γ_r` are `s(1_S + sΓ)^{-1}`, and
`x^{-1/2}(x + Γ)^{-1}dx = s^{-1/2}(1_S + sΓ)^{-1}ds`. `large_family`: with `Γ⁰ = Γ_S(𝐔, 0)` expanded by a family with
`(C_U, 0, δ_U)` and `Γ^J = Γ_S(𝐔, 𝐉) - Γ⁰` by a family with `(C_Iγ, 0, δ_I)`, the family of `(1_S + sΓ⁰)^{-1}`
(`neumann_family`, constant `1 + 2C_U/γ_r ≤ 1 + 2C_U`) and the perturbation `sΓ^J` (constant `C_Iγ/γ_r ≤ C_Iγ`) give
by `second_iii_core_x` a family with the constants `((1 + 2C_U)(1 + 2c₁(¼, ¼δ_I)N''θ_J), 0, ⅛δ_I)`,
`θ_J = c₁(¼, δ_I)N''C_Iγ(1 + 2C_U)`, with index set, walks and numbers independent of `s`, continuous in `s`, and an
expansion of the inverse of `1_S + sΓ` on the `𝔤^c`-valued functions on `S`. The conditions are those of the core:
`2c₁(½, ½δ_U)N''C_U ≤ γ_r` (the second number in the definition of `γ_r`), `c₁(½, ¼δ_I)N''θ_J ≤ ½`,
`27M ≥ r₁(¼, ¼δ_I)`, `δ_I ≤ ½δ_U`, `γ_r ≥ 1`.
-/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}

local notation "E" => (LBond S → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- `r₁(α, δ)` depends on `αδ` only and decreases in it. -/
lemma r1_le_r1 (S : SeqDom) {α δ α' δ' : ℝ} (h0 : 0 < α * δ) (h : α * δ ≤ α' * δ') :
    (S.toContSeq).r1 α' δ' ≤ (S.toContSeq).r1 α δ := by
  unfold Summation.ContSeq.r1
  have hL : (1 : ℝ) ≤ (S.toContSeq).L := by
    have := (S.toContSeq).three_le_L
    exact_mod_cast (show 1 ≤ (S.toContSeq).L by omega)
  have hc : 0 ≤ 16 * Real.log (S.toContSeq).L + 4 := by
    have := Real.log_nonneg hL
    linarith
  exact max_le_max le_rfl (div_le_div_of_nonneg_left hc h0 h)

lemma c1_nn (S : SeqDom) (α δ : ℝ) : 0 ≤ (S.toContSeq).c1 α δ := by
  unfold Summation.ContSeq.c1
  positivity

open Classical in
lemma restrBonds_eq_pi (Sset : Set (LBond S)) :
    restrBonds (N := N) Sset = ContinuousLinearMap.pi fun c => (if c ∈ Sset then (1 : ℂ) else 0) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c := by
  ext1 f
  funext c
  rw [restr_apply]
  simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.proj_apply]
  split_ifs <;> simp

lemma restrBonds_idem (Sset : Set (LBond S)) :
    (restrBonds (N := N) Sset).comp (restrBonds Sset) = restrBonds Sset := by
  ext1 f
  funext c
  rw [ContinuousLinearMap.comp_apply, restr_apply, restr_apply]
  split_ifs <;> simp_all

lemma restrBonds_mem_lieC (Sset : Set (LBond S)) {μ : E} (hμ : ∀ c, μ c ∈ G.lieC) (c : LBond S) :
    restrBonds (N := N) Sset μ c ∈ G.lieC := by
  rw [restr_apply]
  split_ifs
  · exact hμ c
  · exact G.lie_subset_lieC G.zero_mem_lie

include hG in
variable (hD) in
/-- The walks of the family of `(1_S + sΓ⁰)^{-1}`: the one-cube walks and the chains of `ω`. -/
abbrev lfN {I : Type} (ω : I → RWalk hD RW) : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} ⊕ SerIdx ω → RWalk hD RW :=
  Sum.elim (idWalk hD (RW := RW)) (serW ω)

variable (hD) in
/-- The terms of the family of `(1_S + sΓ⁰)^{-1}`: `1_□` and the products of `-sΓ_ι` along the chains. -/
abbrev lfFN (Sset : Set (LBond S)) {I : Type} (ω : I → RWalk hD RW) (Γf : I → Quad S N → E →L[ℂ] E) :
    ℝ → {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} ⊕ SerIdx ω → Quad S N → E →L[ℂ] E :=
  fun s => Sum.elim (fun q (_ : Quad S N) => idTerm hD Sset q) (serK (ω := ω) (fun ι Φ => (-(s : ℂ)) • Γf ι Φ))

variable (hD) in
/-- The chains of the products `-sΓ'_κ 𝒦⁰(s)_j`. -/
abbrev lfS {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) := serW (prodW ω' (lfN hD ω))

variable (hD) in
/-- The indices of the family of `(1_S + s(Γ⁰ + Γ^J))^{-1}`. -/
abbrev lfIdx {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) : Type :=
  ({q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} ⊕ SerIdx ω) ⊕ ProdIdx (lfN hD ω) (lfS hD ω ω')

variable (hD) in
/-- The walks of the family of `(1_S + s(Γ⁰ + Γ^J))^{-1}`. -/
abbrev lfW {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) : lfIdx hD ω ω' → RWalk hD RW :=
  Sum.elim (lfN hD ω) (prodW (lfN hD ω) (lfS hD ω ω'))

variable (hD) in
/-- The terms of the family of `(1_S + s(Γ⁰ + Γ^J))^{-1}`: those of `(1_S + sΓ⁰)^{-1}` and their products with the
chains of `-sΓ'_κ 𝒦⁰(s)_j`. -/
abbrev lfK (Sset : Set (LBond S)) {I I' : Type} (ω : I → RWalk hD RW) (Γf : I → Quad S N → E →L[ℂ] E)
    (ω' : I' → RWalk hD RW) (Γ'f : I' → Quad S N → E →L[ℂ] E) : ℝ → lfIdx hD ω ω' → Quad S N → E →L[ℂ] E :=
  fun s => Sum.elim (lfFN hD Sset ω Γf s) (prodK (ω := lfN hD ω) (ω' := lfS hD ω ω') (lfFN hD Sset ω Γf s)
    (serK (ω := prodW ω' (lfN hD ω)) (prodK (ω := ω') (ω' := lfN hD ω) (fun κ Φ => -((s : ℂ) • Γ'f κ Φ))
      (lfFN hD Sset ω Γf s))))

include hG in
/-- **The family of `(1_S + sΓ)^{-1}`, `s ∈ [0, 1/γ_r]`** (see the module documentation). -/
theorem large_family (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {CU δU CIγ δI γr : ℝ}
    (hCU : 0 ≤ CU) (hCI : 0 ≤ CIγ) (hδI : 0 < δI) (hIU : δI ≤ δU / 2) (hγ : 1 ≤ γr)
    (hγr : 2 * (S.toContSeq).c1 (1 / 2) (δU / 2) * countN2 S.L RW * CU ≤ γr)
    (hθ : (S.toContSeq).c1 (1 / 2) (δI / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) δI * countN2 S.L RW * CIγ * (1 + 2 * CU)) ≤ 1 / 2)
    (hr : (S.toContSeq).r1 (1 / 4) (δI / 4) ≤ RM) (Sset : Set (LBond S))
    {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ} {Γf : I → Quad S N → E →L[ℂ] E}
    (hΓ : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b Γf)
    {I' : Type} {ω' : I' → RWalk hD RW} {b' : I' → ℝ} {Γ'f : I' → Quad S N → E →L[ℂ] E}
    (hΓ' : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CIγ 0 δI ω' b' Γ'f) :
    let ωL := lfW hD ω ω'
    let K := lfK hD Sset ω Γf ω' Γ'f
    ∃ bL : lfIdx hD ω ω' → ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) (1 / γr), IsWalkFamily G (dataKind S) (dataKind S) 𝔔
        ((1 + 2 * CU) * (1 + 2 * (S.toContSeq).c1 (1 / 4) (δI / 4) * countN2 S.L RW *
          ((S.toContSeq).c1 (1 / 4) δI * countN2 S.L RW * CIγ * (1 + 2 * CU)))) 0 (δI / 8) ωL bL (K s)) ∧
      (∀ j Φ, ContinuousOn (fun s => K s j Φ) (Set.Icc 0 (1 / γr))) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (1 / γr), ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        ∀ (Γ0 ΓJ : E →L[ℂ] E), (restrBonds Sset).comp Γ0 = Γ0 → Γ0.comp (restrBonds Sset) = Γ0 →
        (restrBonds Sset).comp ΓJ = ΓJ → ΓJ.comp (restrBonds Sset) = ΓJ →
        (∀ ν c, Γ0 ν c ∈ G.lieC) → (∀ ν c, ΓJ ν c ∈ G.lieC) →
        IsWalkExpansion Γf Φ Γ0 → IsWalkExpansion Γ'f Φ ΓJ →
        ∃ Inv : E →L[ℂ] E, Inv = (restrBonds Sset).comp (Inv.comp (restrBonds Sset)) ∧
          (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
            (restrBonds (N := N) Sset + (s : ℂ) • (Γ0 + ΓJ)) (Inv μ) = restrBonds Sset μ ∧
            Inv ((restrBonds (N := N) Sset + (s : ℂ) • (Γ0 + ΓJ)) μ) = restrBonds Sset μ) ∧
          IsWalkExpansion (K s) Φ Inv := by
  intro ωL K
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dk0 : ∀ U (f : E) y, 0 ≤ (dataKind S).blk U f y := dk.nonneg
  have hγ0 : 0 < γr := by linarith
  have hδU : 0 < δU := by linarith
  set N2 := countN2 S.L RW with hN2def
  have hN2 : 0 ≤ N2 := by rw [hN2def]; unfold countN2; positivity
  have hinv1 : 1 / γr ≤ 1 := (div_le_one hγ0).2 hγ
  have hinv0 : 0 ≤ 1 / γr := by positivity
  -- the family of `(1_S + sΓ⁰)^{-1}`
  have hsmall : (S.toContSeq).c1 (1 / 2) (δU / 2) * N2 * (1 / γr * CU) ≤ 1 / 2 := by
    have e : (S.toContSeq).c1 (1 / 2) (δU / 2) * N2 * (1 / γr * CU) =
        (2 * (S.toContSeq).c1 (1 / 2) (δU / 2) * N2 * CU) * (1 / γr) / 2 := by ring
    rw [e]
    have h1 : (2 * (S.toContSeq).c1 (1 / 2) (δU / 2) * N2 * CU) * (1 / γr) ≤ γr * (1 / γr) :=
      mul_le_mul_of_nonneg_right hγr hinv0
    rw [mul_one_div_cancel hγ0.ne'] at h1
    linarith
  have hrN : (S.toContSeq).r1 (1 / 2) (δU / 2) ≤ RM :=
    (r1_le_r1 S (by positivity : (0 : ℝ) < 1 / 4 * (δI / 4)) (by linarith)).trans hr
  obtain ⟨b₀, hF, hFc, hFe⟩ := neumann_family h28 hsep hRM hδU hγ0 hrN hsmall hΓ
    (isWalkFamily_id (hD := hD) hRM Sset (δU / 2))
  set C₀ := 1 + 2 * (1 / γr * CU) with hC₀def
  have hC₀ : 0 ≤ C₀ := by positivity
  have hC₀le : C₀ ≤ 1 + 2 * CU := by
    have : 1 / γr * CU ≤ CU := mul_le_of_le_one_left hCU hinv1
    linarith
  have hF' : ∀ s ∈ Set.Icc (0 : ℝ) (1 / γr),
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C₀ 0 δI (lfN hD ω) b₀ (lfFN hD Sset ω Γf s) := fun s hs =>
    (hF s hs).mono_rate dk0 hIU
  -- the perturbation `sΓ^J`
  have hK₁ : ∀ s ∈ Set.Icc (0 : ℝ) (1 / γr), IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (1 / γr * CIγ) 0 δI ω'
      (fun κ => 1 / γr * b' κ) (fun κ Φ => (s : ℂ) • Γ'f κ Φ) := fun s hs =>
    hΓ'.const_smul dk0 dk dataKind_act_smul _ (by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2)
  have hc₁ : ∀ κ Φ, ContinuousOn (fun s : ℝ => (s : ℂ) • Γ'f κ Φ) (Set.Icc 0 (1 / γr)) := fun κ Φ =>
    (Complex.continuous_ofReal.smul continuous_const).continuousOn
  have hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / γr) := ⟨le_rfl, hinv0⟩
  -- the conditions of `second_iii_core_x`
  have hr1 : (S.toContSeq).r1 (1 / 4) δI ≤ RM :=
    (r1_le_r1 S (by positivity : (0 : ℝ) < 1 / 4 * (δI / 4)) (by linarith)).trans hr
  have hr2 : (S.toContSeq).r1 (1 / 2) (δI / 2 / 2) ≤ RM :=
    (r1_le_r1 S (by positivity : (0 : ℝ) < 1 / 4 * (δI / 4)) (by linarith)).trans hr
  have hr3 : (S.toContSeq).r1 (1 / 4) (δI / 2 / 2) ≤ RM :=
    (r1_le_r1 S (by positivity : (0 : ℝ) < 1 / 4 * (δI / 4)) (by linarith)).trans hr
  have hprod : 1 / γr * CIγ * C₀ ≤ CIγ * (1 + 2 * CU) := by
    have h1 : 1 / γr * CIγ ≤ CIγ := mul_le_of_le_one_left hCI hinv1
    exact mul_le_mul h1 hC₀le hC₀ hCI
  have hq := c1_nn S (1 / 4) δI
  have hh := c1_nn S (1 / 2) (δI / 4)
  have hq4 := c1_nn S (1 / 4) (δI / 4)
  have hθW : (S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (1 / γr * CIγ) * C₀ ≤
      (S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU) := by
    have e1 : (S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (1 / γr * CIγ) * C₀ =
        ((S.toContSeq).c1 (1 / 4) δI * N2) * (1 / γr * CIγ * C₀) := by simp; ring
    have e2 : (S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU) =
        ((S.toContSeq).c1 (1 / 4) δI * N2) * (CIγ * (1 + 2 * CU)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hq hN2)
  have hθW0 : 0 ≤ (S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (1 / γr * CIγ) * C₀ := by
    have : 0 ≤ (S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 := by positivity
    exact mul_nonneg (mul_nonneg this (mul_nonneg hinv0 hCI)) hC₀
  have e4 : δI / 2 / 2 = δI / 4 := by ring
  have hθ' : (S.toContSeq).c1 (1 / 2) (δI / 2 / 2) * N2 *
      ((S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (1 / γr * CIγ) * C₀) ≤ 1 / 2 := by
    rw [e4]
    exact (mul_le_mul_of_nonneg_left hθW (mul_nonneg hh hN2)).trans hθ
  obtain ⟨bL, hK, hKc, hKe⟩ := second_iii_core_x hG h28 hsep hRM (𝔔 := 𝔔) (θ₁ := 1 / γr * CIγ)
    (C₀ := C₀) hδI hr1 hr2 hr3 hθ' (Set.Icc 0 (1 / γr)) hs0 hK₁ hc₁ hF' hFc
  refine ⟨bL, fun s hs => ?_, hKc, ?_⟩
  · -- the constant
    have e8 : δI / 2 / 2 / 2 = δI / 8 := by ring
    have hfam := hK s hs
    rw [e8] at hfam
    refine hfam.mono_const ?_
    rw [e4]
    set θ := (S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (1 / γr * CIγ) * C₀
    have ha : 0 ≤ (S.toContSeq).c1 (1 / 4) (δI / 4) * N2 := mul_nonneg hq4 hN2
    have e5 : C₀ + (S.toContSeq).c1 (1 / 4) (δI / 4) * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 * C₀ * (2 * θ) =
        C₀ * (1 + 2 * ((S.toContSeq).c1 (1 / 4) (δI / 4) * N2) * θ) := by simp; ring
    have e6 : (1 + 2 * CU) * (1 + 2 * (S.toContSeq).c1 (1 / 4) (δI / 4) * N2 *
        ((S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU))) =
        (1 + 2 * CU) * (1 + 2 * ((S.toContSeq).c1 (1 / 4) (δI / 4) * N2) *
          ((S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU))) := by ring
    rw [e5, e6]
    have h2 : 1 + 2 * ((S.toContSeq).c1 (1 / 4) (δI / 4) * N2) * θ ≤
        1 + 2 * ((S.toContSeq).c1 (1 / 4) (δI / 4) * N2) *
          ((S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU)) := by
      have := mul_le_mul_of_nonneg_left hθW (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha)
      linarith
    exact mul_le_mul hC₀le h2 (by positivity) (by linarith)
  · -- the expansion
    intro s hs Φ hΦ Γ0 ΓJ hR0l hR0r hRJl hRJr hL0 hLJ hΓe hΓ'e
    set R := restrBonds (N := N) Sset with hRdef
    have hRR : R.comp R = R := restrBonds_idem Sset
    have hTe : IsWalkExpansion (fun q (_ : Quad S N) => idTerm hD Sset q) Φ R := by
      rw [hRdef, restrBonds_eq_pi]
      exact isWalkExpansion_id Sset (fun _ _ => Set.mem_univ _) Φ
    obtain ⟨Inv₀, i1, i2, i3, i4⟩ := hFe s hs Φ hΦ R Γ0 hRR hR0l hR0r hTe hΓe
    have hRInv : R.comp Inv₀ = Inv₀ := by
      rw [i1, ← ContinuousLinearMap.comp_assoc, hRR]
    have hInv₀ : ∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv₀ μ c ∈ G.lieC) ∧
        (R + (s : ℂ) • Γ0) (Inv₀ μ) = R μ ∧ Inv₀ ((R + (s : ℂ) • Γ0) μ) = R μ := by
      intro μ hμ
      have h2 : (R + (s : ℂ) • Γ0) (Inv₀ μ) = R μ := by
        rw [← ContinuousLinearMap.comp_apply, i2]
      have h3 : Inv₀ ((R + (s : ℂ) • Γ0) μ) = R μ := by
        rw [← ContinuousLinearMap.comp_apply, i3]
      refine ⟨fun c => ?_, h2, h3⟩
      have hRI : R (Inv₀ μ) = Inv₀ μ := by rw [← ContinuousLinearMap.comp_apply, hRInv]
      have h4 : Inv₀ μ = R μ - (s : ℂ) • Γ0 (Inv₀ μ) := by
        rw [add_apply, smul_apply, hRI] at h2
        rw [← h2]
        abel
      rw [h4, Pi.sub_apply, Pi.smul_apply]
      exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).sub_mem
        ((G.mem_lieCSubmodule hG).2 (restrBonds_mem_lieC Sset hμ c))
        ((G.lieCSubmodule hG).smul_mem _ ((G.mem_lieCSubmodule hG).2 (hL0 _ c))))
    have hRDl : R.comp ((s : ℂ) • ΓJ) = (s : ℂ) • ΓJ := by rw [ContinuousLinearMap.comp_smul, hRJl]
    have hRDr : ((s : ℂ) • ΓJ).comp R = (s : ℂ) • ΓJ := by rw [ContinuousLinearMap.smul_comp, hRJr]
    have hDlie : ∀ ν c, ((s : ℂ) • ΓJ) ν c ∈ G.lieC := fun ν c => by
      rw [smul_apply, Pi.smul_apply]
      exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem _ ((G.mem_lieCSubmodule hG).2 (hLJ ν c)))
    have hK₁e : IsWalkExpansion (fun κ Φ => (s : ℂ) • Γ'f κ Φ) Φ ((s : ℂ) • ΓJ) := fun f => by
      simpa using (hΓ'e f).const_smul (s : ℂ)
    obtain ⟨Inv, j1, j2, j3⟩ := hKe s hs Φ hΦ R ((s : ℂ) • ΓJ) (R + (s : ℂ) • Γ0) Inv₀ hRR hRDl hRDr hDlie
      hK₁e i1 hInv₀ i4
    refine ⟨Inv, j1, fun μ hμ => ?_, j3⟩
    rw [smul_add, ← add_assoc]
    exact j2 μ hμ

end WalkFamilies
end CoreLean

end
