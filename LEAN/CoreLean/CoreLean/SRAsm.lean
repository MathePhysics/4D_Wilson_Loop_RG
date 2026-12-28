module

public import CoreLean.SRLarge
public import CoreLean.SRSpec
public import CoreLean.SRScalar
public import CoreLean.SREig

@[expose] public section

/-! # `lem:square-root-walks`: the family of `Γ_S(𝐔, 𝐉)^{-1/2}`

`square_root_core`: from the family `(Γ_ι)` of `Γ⁰ = Γ_S(𝐔, 0)` with `(C_U, 0, δ_U)`, the family `(Γ'_κ)` of
`Γ - Γ⁰` with `(C_Iγ, 0, δ_I)`, and the family `𝒦(x)`, `x ∈ [0, γ_r]`, of `(x + Γ)^{-1}` with `(2C^U_inv, 0, δ_I)`
(`lem:unit-second-entry`(iii)), the terms `1_S(π^{-1}∫_0^{γ_r}x^{-1/2}𝒦(x)_j dx)1_S` and
`1_S(π^{-1}∫_0^{1/γ_r}s^{-1/2}𝒦'(s)_j ds)1_S`, with `𝒦'(s)` the family of `(1_S + sΓ)^{-1}` of `large_family` (the
substitution `s = 1/x` in `π^{-1}∫_{γ_r}^∞x^{-1/2}(x + Γ)^{-1}dx`), form a family with the constants
`(C_{1/2}, 0, ⅛δ_I)`,
`C_{1/2} = (4/π)γ_r^{1/2}C^U_inv + (2/π)γ_r^{-1/2}(1 + 2C_U)(1 + 2c₁(¼, ¼δ_I)N''θ_J)`,
whose outputs vanish off `S` and which read their inputs on `S`. At an admissible quadruple at which `Γ` is symmetric
and positive definite for the real Hilbert–Schmidt form on the `𝔤`-valued functions on `S`, the family is an
expansion of an operator `Sq = 1_S Sq 1_S` which on these functions is `Γ^{-1/2}`: it preserves them, `Sq²Γ = I`,
`SqΓ = ΓSq`, `Sq` is symmetric and positive definite. On an eigenvector `v` of `Γ` with eigenvalue `λ > 0` the two
integrals give `π^{-1}(∫_0^{γ_r}x^{-1/2}(x + λ)^{-1}dx + ∫_0^{1/γ_r}s^{-1/2}(1 + sλ)^{-1}ds)v = λ^{-1/2}v`
(`inv_sqrt_split`), and the eigenvectors span (`exists_eigenbasis_of_form`, `sqrt_of_eigen`).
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
/-- **`lem:square-root-walks`** on one walk sequence (see the module documentation). -/
theorem square_root_core (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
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
    (hc₁ : ∀ j Φ, ContinuousOn (fun x => K₁ x j Φ) (Icc 0 γr)) :
    let ωS := Sum.elim ω₁ (lfW hD ω ω')
    let Ksq := fun (l : J₁ ⊕ lfIdx hD ω ω') (Φ : Quad S N) => (restrBonds Sset).comp
      ((Sum.elim (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • lfK hD Sset ω Γf ω' Γ'f x j Φ) l Φ).comp
        (restrBonds Sset))
    ∃ bS : J₁ ⊕ lfIdx hD ω ω' → ℝ,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔
        (4 / Real.pi * γr ^ (1 / 2 : ℝ) * CinvU + 2 / Real.pi * γr ^ (-(1 / 2 : ℝ)) *
          ((1 + 2 * CU) * (1 + 2 * (S.toContSeq).c1 (1 / 4) (δI / 4) * countN2 S.L RW *
            ((S.toContSeq).c1 (1 / 4) δI * countN2 S.L RW * CIγ * (1 + 2 * CU))))) 0 (δI / 8) ωS bS Ksq ∧
      (∀ l Φ, (restrBonds Sset).comp (Ksq l Φ) = Ksq l Φ ∧ (Ksq l Φ).comp (restrBonds Sset) = Ksq l Φ) ∧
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
        ∃ Sq : E →L[ℂ] E, Sq = (restrBonds Sset).comp (Sq.comp (restrBonds Sset)) ∧ IsWalkExpansion Ksq Φ Sq ∧
          ∀ μ ∈ realOn hG Sset, Sq μ ∈ realOn hG Sset ∧ Sq (Sq (Γ μ)) = μ ∧ Sq (Γ μ) = Γ (Sq μ) ∧
            (∀ ν ∈ realOn hG Sset, formB (Sq μ) ν = formB μ (Sq ν)) ∧ (μ ≠ 0 → 0 < formB (Sq μ) μ) := by
  intro ωSx Ksqx
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dk0 : ∀ U (f : E) y, 0 ≤ (dataKind S).blk U f y := dk.nonneg
  have hγ0 : 0 < γr := by linarith
  have hδ8 : 0 ≤ δI / 8 := by positivity
  obtain ⟨b₂, hK₂, hK₂c, hK₂e⟩ :=
    large_family hG h28 hsep hRM hCU hCI hδI hIU hγ hγr hθ hr Sset hSD hΓ hΓ'
  let K₂ := lfK hD Sset ω Γf ω' Γ'f
  obtain ⟨b₁', hS⟩ := weighted_family (hD := hD) hRM hloc (a := γr) hγ0.le hδI.le hK₁ hc₁
  obtain ⟨b₂', hL⟩ := weighted_family (hD := hD) hRM hloc (a := 1 / γr) (by positivity) hδ8 hK₂ hK₂c
  have hU := (hS.mono_rate dk0 (by linarith : δI / 8 ≤ δI)).sumElim hL
  have hfin := isWalkFamily_restr Sset hU
  have hRR : (restrBonds (N := N) Sset).comp (restrBonds Sset) = restrBonds Sset := CoreLean.WalkFamilies.restr_idem Sset
  have hRf : ∀ f, restrBonds (N := N) Sset (restrBonds Sset f) = restrBonds Sset f := fun f => by
    rw [← ContinuousLinearMap.comp_apply, hRR]
  refine ⟨Sum.elim b₁' b₂', hfin.mono_const (le_of_eq ?_), fun l Φ => ⟨?_, ?_⟩, ?_⟩
  · -- the constant
    have e : (1 / γr) ^ (1 / 2 : ℝ) = γr ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hγ0.le, ← Real.inv_rpow hγ0.le, inv_eq_one_div]
    rw [e]
    ring
  · rw [← ContinuousLinearMap.comp_assoc, hRR]
  · simp only [Ksqx, ContinuousLinearMap.comp_assoc, hRR]
  -- the expansion
  intro Φ hΦ Γ0 Γ hR0l hR0r hRl hRr hL0 hL hΓe hΓ'e hsm hΓreal hΓsymm hΓpos
  obtain ⟨-, hexpand⟩ := expansion_tsum hRM hδ8 hfin hΦ
  set R := restrBonds (N := N) Sset with hRdef
  set Sq := ∑' l, R.comp ((Sum.elim (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
    (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • K₂ x j Φ) l Φ).comp R) with hSqdef
  -- `Sq = 1_S Sq 1_S`
  have hSqR : ∀ f, Sq (R f) = Sq f := fun f => by
    have h := hexpand (R f)
    simp only [ContinuousLinearMap.comp_apply, hRf] at h
    have h' := hexpand f
    simp only [ContinuousLinearMap.comp_apply] at h'
    exact h.unique h'
  have hRSq : ∀ f, R (Sq f) = Sq f := fun f => by
    have h := (hexpand f).mapL R
    simp only [ContinuousLinearMap.comp_apply, hRf] at h
    have h' := hexpand f
    simp only [ContinuousLinearMap.comp_apply] at h'
    exact h.unique h'
  have hSqRR : Sq = R.comp (Sq.comp R) := by
    ext1 f
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hSqR, hRSq]
  -- `Γ - Γ⁰`
  have hRJl : R.comp (Γ - Γ0) = Γ - Γ0 := by rw [ContinuousLinearMap.comp_sub, hRl, hR0l]
  have hRJr : (Γ - Γ0).comp R = Γ - Γ0 := by rw [ContinuousLinearMap.sub_comp, hRr, hR0r]
  have hLJ : ∀ ν c, (Γ - Γ0) ν c ∈ G.lieC := fun ν c => by
    rw [sub_apply, Pi.sub_apply]
    exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).sub_mem ((G.mem_lieCSubmodule hG).2 (hL ν c))
      ((G.mem_lieCSubmodule hG).2 (hL0 ν c)))
  have hΓJ : Γ0 + (Γ - Γ0) = Γ := by abel
  -- the eigenvectors
  have heig : ∀ v ∈ realOn hG Sset, ∀ l : ℝ, 0 < l → Γ v = (l : ℂ) • v →
      Sq v = ((1 / Real.sqrt l : ℝ) : ℂ) • v := by
    intro v hv l hl hΓv
    have hRv : R v = v := hv.1
    have hvC : ∀ (t : ℝ) c, (((t : ℝ) : ℂ) • v) c ∈ G.lieC := fun t c => by
      rw [Pi.smul_apply]
      exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem _
        ((G.mem_lieCSubmodule hG).2 (G.lie_subset_lieC (hv.2 c))))
    have hsmall : ∀ x ∈ Ioc (0 : ℝ) γr, HasSum (fun j => K₁ x j Φ v) (((1 / (x + l) : ℝ) : ℂ) • v) := by
      intro x hx
      obtain ⟨Inv, -, hInv, hexp⟩ := hsm x (Ioc_subset_Icc_self hx)
      have hA : ((x : ℂ) • R + Γ) v = ((x + l : ℝ) : ℂ) • v := by
        rw [add_apply, smul_apply, hRv, hΓv, ← add_smul,
          Complex.ofReal_add]
      have h := resolvent_eigen (add_pos hx.1 hl).ne' hA hRv ((hInv _ (hvC (1 / (x + l)))).2.2)
      rw [← h]
      exact hexp v
    have hlarge : ∀ s ∈ Ioc (0 : ℝ) (1 / γr),
        HasSum (fun j => K₂ s j Φ v) (((1 / (1 + s * l) : ℝ) : ℂ) • v) := by
      intro s hs
      obtain ⟨Inv, -, hInv, hexp⟩ := hK₂e s (Ioc_subset_Icc_self hs) Φ hΦ Γ0 (Γ - Γ0) hR0l hR0r hRJl hRJr
        hL0 hLJ hΓe hΓ'e
      have hA : (R + (s : ℂ) • (Γ0 + (Γ - Γ0))) v = ((1 + s * l : ℝ) : ℂ) • v := by
        rw [hΓJ, add_apply, smul_apply, hRv, hΓv, smul_smul,
          Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, add_smul, one_smul]
      have h := resolvent_eigen (by have := mul_nonneg hs.1.le hl.le; linarith : (1 + s * l) ≠ 0) hA hRv
        ((hInv _ (hvC (1 / (1 + s * l)))).2.2)
      rw [← h]
      exact hexp v
    have h1 := eigen_part (hD := hD) (𝔔 := 𝔔) hRM hγ0.le hδI.le hK₁ hc₁ hΦ hsmall
    have h2 := eigen_part (hD := hD) (𝔔 := 𝔔) hRM (by positivity : (0 : ℝ) ≤ 1 / γr) hδ8 hK₂ hK₂c hΦ hlarge
    have h1' := h1.mapL R
    have h2' := h2.mapL R
    rw [map_smul, hRv] at h1' h2'
    have hcomb : HasSum (fun l => R ((Sum.elim
        (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • K₂ x j Φ) l Φ) (R v)))
        (((∫ x in Ioc 0 γr, sqWeight x * (1 / (x + l)) : ℝ) : ℂ) • v +
          ((∫ x in Ioc 0 (1 / γr), sqWeight x * (1 / (1 + x * l)) : ℝ) : ℂ) • v) := by
      rw [hRv]
      exact HasSum.sum (f := fun l => R ((Sum.elim
        (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • K₂ x j Φ) l Φ) v)) h1' h2'
    have hSqv := (hexpand v).unique hcomb
    rw [hSqv, ← add_smul, ← Complex.ofReal_add]
    congr 2
    have e1 : ∫ x in Ioc 0 γr, sqWeight x * (1 / (x + l)) =
        Real.pi⁻¹ * ∫ x in (0 : ℝ)..γr, 1 / (Real.sqrt x * (x + l)) := by
      rw [intervalIntegral.integral_of_le hγ0.le, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
      unfold sqWeight
      rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
      field_simp
    have e2 : ∫ x in Ioc 0 (1 / γr), sqWeight x * (1 / (1 + x * l)) =
        Real.pi⁻¹ * ∫ x in (0 : ℝ)..(1 / γr), 1 / (Real.sqrt x * (1 + x * l)) := by
      rw [intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
      unfold sqWeight
      rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
      field_simp
    rw [e1, e2, ← mul_add]
    exact SRScalar.inv_sqrt_split hl hγ0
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
  have hSqV : ∀ μ ∈ V, Sq μ ∈ V := by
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
  let A := restrictReal V Sq hSqV
  have hA : ∀ (v : V) (l : ℝ), 0 < l → T v = l • v → A v = (1 / Real.sqrt l) • v := fun v l hl hTv => by
    apply Subtype.ext
    show Sq (v : E) = (((1 / Real.sqrt l) • v : V) : E)
    rw [Submodule.coe_smul, heig v v.2 l hl (hcoe v l hTv), smulE]
  obtain ⟨p1, p2, p3, p4⟩ := SRSpec.sqrt_of_eigen B hBs hBp T hT hTp A hA
  refine ⟨Sq, hSqRR, hexpand, fun μ hμ => ⟨hSqV μ hμ, congrArg Subtype.val (p1 ⟨μ, hμ⟩),
    congrArg Subtype.val (p2 ⟨μ, hμ⟩), fun ν hν => p3 ⟨μ, hμ⟩ ⟨ν, hν⟩, fun hμ0 =>
      p4 ⟨μ, hμ⟩ fun h => hμ0 (congrArg Subtype.val h)⟩⟩

end WalkFamilies
end CoreLean

end
