module

public import CoreLean.SRLarge
public import CoreLean.PresLie
public import CoreLean.LGScale
public import CoreLean.US10a

@[expose] public section

/-! # `lem:logarithm-walks`: the family of `(x + Γ)^{-1} - x^{-1}` for `x ≥ γ_r`, after `s = 1/x`

With `s = 1/x`, `(x + Γ)^{-1} - x^{-1}1_S = s((1_S + sΓ)^{-1} - 1_S)` on the functions on `S`. For `t ∈ [0, s₀]`,
`s₀ = 1/γ_r`, the construction of the core at `x = 1/t`: the products `P_t` of the terms `-tΓ_ι` along linked
sequences (`lem:walk-expansion-product`(ii)), an expansion of `(I + tΓ⁰)^{-1} - I`; the family `F_t` of the identity and
`P_t`, of `(1_S + tΓ⁰)^{-1}`; the products `H_t` of the terms `-tΓ'_κ` with those of `F_t` (part (i)); their products
`W_t` along linked sequences (part (ii)), of `(I + tΓ^J(1_S + tΓ⁰)^{-1})^{-1} - I`; and the products `B_t` of the terms
of `F_t` and `W_t` (part (i)). The union of `P_t` and `B_t` is an expansion of `(1_S + tΓ)^{-1} - 1_S`, with the
inverse of `inv_perturb_restricted`. Its index set and walks do not depend on `t`, and every term at `t` is
`(t/s₀)^{e_λ}` times the term at `s₀`, with `e_λ ≥ 1` the number of factors `-tΓ_ι`, `-tΓ'_κ` (`foldr_smul`).
`log_large_core` records the family at `s₀`, with the constant `s₀C'_log`,
`C'_log = 2C_U + 2(1 + 2C_U)c₁(¼, ¼δ_I)N''θ_J`, the exponents `e_λ`, and the expansions at every `t`.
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

variable (hD) in
/-- The walks of the products `(-tΓ'_κ)F_j` of `log_large_core`. -/
abbrev lgH {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) := prodW ω' (lfN hD ω)

variable (hD) in
/-- The chains of the products `(-tΓ'_κ)F_j`. -/
abbrev lgW {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) := serW (lgH hD ω ω')

variable (hD) in
/-- The indices of the family of `log_large_core`: the chains of `ω` and the linked pairs of `F` and the chains. -/
abbrev lgIdx {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) : Type :=
  SerIdx ω ⊕ ProdIdx (lfN hD ω) (lgW hD ω ω')

variable (hD) in
/-- The walks of the family of `log_large_core`. -/
abbrev lgL {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) : lgIdx hD ω ω' → RWalk hD RW :=
  Sum.elim (serW ω) (prodW (lfN hD ω) (lgW hD ω ω'))

variable (hD) in
/-- The terms `(-tΓ'_κ)F_j(t)`. -/
abbrev lgHx (Sset : Set (LBond S)) {I I' : Type} (ω : I → RWalk hD RW) (Γf : I → Quad S N → E →L[ℂ] E)
    (ω' : I' → RWalk hD RW) (Γ'f : I' → Quad S N → E →L[ℂ] E) (t : ℝ) :
    ProdIdx ω' (lfN hD ω) → Quad S N → E →L[ℂ] E :=
  prodK (ω := ω') (ω' := lfN hD ω) (fun κ Φ => (-(t : ℂ)) • Γ'f κ Φ) (lfFN hD Sset ω Γf t)

variable (hD) in
/-- The terms of the family of `log_large_core` at `t`: the products of `-tΓ_ι` along the chains, and the products of
`F_j(t)` with the products of `(-tΓ'_κ)F_j(t)` along the chains. -/
abbrev lgT0 (Sset : Set (LBond S)) {I I' : Type} (ω : I → RWalk hD RW) (Γf : I → Quad S N → E →L[ℂ] E)
    (ω' : I' → RWalk hD RW) (Γ'f : I' → Quad S N → E →L[ℂ] E) (t : ℝ) :
    lgIdx hD ω ω' → Quad S N → E →L[ℂ] E :=
  Sum.elim (serK (ω := ω) (fun ι Φ => (-(t : ℂ)) • Γf ι Φ))
    (prodK (ω := lfN hD ω) (ω' := lgW hD ω ω') (lfFN hD Sset ω Γf t)
      (serK (ω := lgH hD ω ω') (lgHx hD Sset ω Γf ω' Γ'f t)))

variable (hD) in
/-- The degree in `t` of a term of `F`: `0` for `1_□`, the length of the chain otherwise. -/
abbrev lgdF {I : Type} (ω : I → RWalk hD RW) : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} ⊕ SerIdx ω → ℕ :=
  Sum.elim (fun _ => 0) (fun l => l.1.length)

variable (hD) in
/-- The degrees in `t` of the terms of the family of `log_large_core`. -/
abbrev lgE {I I' : Type} (ω : I → RWalk hD RW) (ω' : I' → RWalk hD RW) : lgIdx hD ω ω' → ℕ :=
  Sum.elim (fun l => l.1.length) (fun q => lgdF hD ω q.1.1 + (q.1.2.1.map fun q' => 1 + lgdF hD ω q'.1.2).sum)

include hG in
/-- **The family of `s^{-1}((1_S + sΓ)^{-1} - 1_S)` at `s₀`, its exponents, and the expansions at every `s`** (see the
module documentation). -/
theorem log_large_core (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {CU δU CIγ δI γr : ℝ}
    (hCU : 0 ≤ CU) (hCI : 0 ≤ CIγ) (hδI : 0 < δI) (hIU : δI ≤ δU / 2) (hγ : 1 ≤ γr)
    (hγr : 2 * (S.toContSeq).c1 (1 / 2) (δU / 2) * countN2 S.L RW * CU ≤ γr)
    (hθ : (S.toContSeq).c1 (1 / 2) (δI / 4) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) δI * countN2 S.L RW * CIγ * (1 + 2 * CU)) ≤ 1 / 2)
    (hr : (S.toContSeq).r1 (1 / 4) (δI / 4) ≤ RM) (Sset : Set (LBond S))
    {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ} {Γf : I → Quad S N → E →L[ℂ] E}
    (hΓ : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δU ω b Γf)
    {I' : Type} {ω' : I' → RWalk hD RW} {b' : I' → ℝ} {Γ'f : I' → Quad S N → E →L[ℂ] E}
    (hΓ' : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CIγ 0 δI ω' b' Γ'f)
    (hΓl : ∀ ι Φ, PresLie G (Γf ι Φ)) (hΓ'l : ∀ κ Φ, PresLie G (Γ'f κ Φ)) :
    let ωL := lgL hD ω ω'
    let T₀ := lgT0 hD Sset ω Γf ω' Γ'f (1 / γr)
    let e := lgE hD ω ω'
    ∃ bL : lgIdx hD ω ω' → ℝ,
      (∀ l, 1 ≤ e l) ∧ (∀ l Φ, PresLie G (T₀ l Φ)) ∧
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔
        (1 / γr * (2 * CU + 2 * (1 + 2 * CU) * (S.toContSeq).c1 (1 / 4) (δI / 4) * countN2 S.L RW *
          ((S.toContSeq).c1 (1 / 4) δI * countN2 S.L RW * CIγ * (1 + 2 * CU)))) 0 (δI / 8) ωL bL T₀ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (1 / γr), ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        ∀ (Γ0 ΓJ : E →L[ℂ] E), (restrBonds Sset).comp Γ0 = Γ0 → Γ0.comp (restrBonds Sset) = Γ0 →
        (restrBonds Sset).comp ΓJ = ΓJ → ΓJ.comp (restrBonds Sset) = ΓJ →
        (∀ ν c, Γ0 ν c ∈ G.lieC) → (∀ ν c, ΓJ ν c ∈ G.lieC) →
        IsWalkExpansion Γf Φ Γ0 → IsWalkExpansion Γ'f Φ ΓJ →
        ∃ Inv : E →L[ℂ] E, Inv = (restrBonds Sset).comp (Inv.comp (restrBonds Sset)) ∧
          (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
            (restrBonds (N := N) Sset + (s : ℂ) • (Γ0 + ΓJ)) (Inv μ) = restrBonds Sset μ ∧
            Inv ((restrBonds (N := N) Sset + (s : ℂ) • (Γ0 + ΓJ)) μ) = restrBonds Sset μ) ∧
          ∀ f, HasSum (fun l => (((s * γr) ^ e l : ℝ) : ℂ) • T₀ l Φ f)
            ((Inv - restrBonds (N := N) Sset : E →L[ℂ] E) f) := by
  intro ωLx T₀x ex₀
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dk0 : ∀ U (f : E) y, 0 ≤ (dataKind S).blk U f y := dk.nonneg
  have hγ0 : 0 < γr := by linarith
  have hδU : 0 < δU := by linarith
  set N2 := countN2 S.L RW with hN2def
  have hN2 : 0 ≤ N2 := by rw [hN2def]; unfold countN2; positivity
  set s₀ := 1 / γr with hs₀def
  have hs₀ : 0 < s₀ := by positivity
  have hs₀1 : s₀ ≤ 1 := (div_le_one hγ0).2 hγ
  have hX0 : s₀ ∈ Set.Icc (0 : ℝ) s₀ := ⟨hs₀.le, le_rfl⟩
  obtain ⟨hwi, hwii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  have hp0 : ∀ δ' : ℝ, 0 < δ' → 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ δ' * RM := fun δ' h => by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    exact mul_nonneg h.le (Nat.cast_nonneg _)
  have hq := CoreLean.WalkFamilies.c1_nonnegS S (1 / 4) δI
  have hh := CoreLean.WalkFamilies.c1_nonnegS S (1 / 2) (δI / 4)
  have hq4 := CoreLean.WalkFamilies.c1_nonnegS S (1 / 4) (δI / 4)
  have hhU := CoreLean.WalkFamilies.c1_nonnegS S (1 / 2) (δU / 2)
  have hpos4 : (0 : ℝ) < 1 / 4 * (δI / 4) := by positivity
  have hr1 : (S.toContSeq).r1 (1 / 4) δI ≤ RM := (r1_le_r1 S hpos4 (by linarith)).trans hr
  have hr2 : (S.toContSeq).r1 (1 / 2) (δI / 2 / 2) ≤ RM := (r1_le_r1 S hpos4 (by linarith)).trans hr
  have hr3 : (S.toContSeq).r1 (1 / 4) (δI / 2 / 2) ≤ RM := (r1_le_r1 S hpos4 (by linarith)).trans hr
  have hrA : (S.toContSeq).r1 (1 / 2) (δU / 2) ≤ RM := (r1_le_r1 S hpos4 (by linarith)).trans hr
  have hδ2 : 0 < δI / 2 := by linarith
  have hδ4 : 0 < δI / 2 / 2 := by linarith
  have e4 : δI / 2 / 2 = δI / 4 := by ring
  -- A: the products of the terms `-tΓ_ι`
  have hGt : ∀ t ∈ Set.Icc (0 : ℝ) s₀, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (t * CU) 0 δU ω
      (fun ι => t * b ι) (fun ι Φ => (-(t : ℂ)) • Γf ι Φ) := fun t ht =>
    hΓ.const_smul dk0 dk dataKind_act_smul _ (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1])
  have hsmallA : ∀ t ∈ Set.Icc (0 : ℝ) s₀, (S.toContSeq).c1 (1 / 2) (δU / 2) * N2 * (t * CU) ≤ 1 / 2 := by
    intro t ht
    have h1 : (2 * (S.toContSeq).c1 (1 / 2) (δU / 2) * N2 * CU) * t ≤ γr * s₀ :=
      mul_le_mul hγr ht.2 ht.1 hγ0.le
    rw [hs₀def, mul_one_div_cancel hγ0.ne'] at h1
    have e : (S.toContSeq).c1 (1 / 2) (δU / 2) * N2 * (t * CU) =
        (2 * (S.toContSeq).c1 (1 / 2) (δU / 2) * N2 * CU) * t / 2 := by ring
    rw [e]
    linarith
  have stepA := fun t (ht : t ∈ Set.Icc (0 : ℝ) s₀) => hwii (dataKind S) dk 𝔔 (t * CU) δU ω
    (fun ι => t * b ι) (fun ι Φ => (-(t : ℂ)) • Γf ι Φ) (hGt t ht) hδU hrA (hsmallA t ht)
  obtain ⟨ωA, hcA, -, -⟩ := stepA s₀ hX0
  obtain rfl : ωA = serW ω := funext fun l => RWalk.ext_cubes (hcA l)
  let ωA := serW ω
  let LA := {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')}
  let PA := fun (t : ℝ) (l : LA) (Φ : Quad S N) =>
    l.1.foldr (fun ι T => ((-(t : ℂ)) • Γf ι Φ).comp T) (ContinuousLinearMap.id ℂ E)
  let bA := fun (t : ℝ) (l : LA) =>
    (S.toContSeq).c1 (1 / 2) (δU / 2) ^ (l.1.length - 1) * (l.1.map fun ι => t * b ι).prod
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) s₀,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (2 * (t * CU)) 0 (δU / 2) ωA (bA t) (PA t) := by
    intro t ht
    obtain ⟨ω'', hc'', hf'', -⟩ := stepA t ht
    have e : ω'' = ωA := funext fun l => RWalk.ext_cubes ((hc'' l).trans (hcA l).symm)
    subst e
    exact hf''
  -- F: the identity and `A`
  let CQ := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
  let ωF : CQ ⊕ LA → RWalk hD RW := Sum.elim (idWalk hD (RW := RW)) ωA
  let bF := fun (t : ℝ) => Sum.elim (fun _ : CQ => (1 : ℝ)) (bA t)
  let Fx := fun (t : ℝ) => Sum.elim (fun (q : CQ) (_ : Quad S N) => idTerm hD Sset q) (PA t)
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) s₀,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (1 + 2 * (t * CU)) 0 δI ωF (bF t) (Fx t) := fun t ht =>
    ((isWalkFamily_id (hD := hD) (𝔔 := 𝔔) hRM Sset (δU / 2)).sumElim (hA t ht)).mono_rate dk0 hIU
  -- H: the products `(-tΓ'_κ)F_j`
  have hK1 : ∀ t ∈ Set.Icc (0 : ℝ) s₀, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (t * CIγ) 0 δI ω'
      (fun κ => t * b' κ) (fun κ Φ => (-(t : ℂ)) • Γ'f κ Φ) := fun t ht =>
    hΓ'.const_smul dk0 dk dataKind_act_smul _ (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1])
  have stepH := fun t (ht : t ∈ Set.Icc (0 : ℝ) s₀) => hwi (dataKind S) (dataKind S) (dataKind S) dk dk dk 𝔔
    (t * CIγ) (1 + 2 * (t * CU)) 0 0 δI ω' (fun κ => t * b' κ) (fun κ Φ => (-(t : ℂ)) • Γ'f κ Φ) ωF (bF t) (Fx t)
    (hK1 t ht) (hF t ht) hδI hr1 (hp0 δI hδI)
  obtain ⟨-, ωH, hcH, -, -⟩ := stepH s₀ hX0
  obtain rfl : ωH = prodW ω' ωF := funext fun q => RWalk.ext_cubes (hcH q)
  let ωH := prodW ω' ωF
  let QH := {q : I' × (CQ ⊕ LA) // (ω' q.1).Linked (ωF q.2)}
  let Hx := fun (t : ℝ) (q : QH) (Φ : Quad S N) => ((-(t : ℂ)) • Γ'f q.1.1 Φ).comp (Fx t q.1.2 Φ)
  let bH := fun (t : ℝ) (q : QH) =>
    (S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * (t * b' q.1.1) * bF t q.1.2
  let θH := fun (t : ℝ) =>
    (S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (t * CIγ) * (1 + 2 * (t * CU))
  have hH : ∀ t ∈ Set.Icc (0 : ℝ) s₀,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (θH t) 0 (δI / 2) ωH (bH t) (Hx t) := by
    intro t ht
    obtain ⟨-, ω'', hc'', hf'', -⟩ := stepH t ht
    have e : ω'' = ωH := funext fun q => RWalk.ext_cubes ((hc'' q).trans (hcH q).symm)
    subst e
    exact hf''.congr_params rfl (by norm_num) rfl
  -- W: the products of the terms of `H` along linked sequences
  have hθH : ∀ t ∈ Set.Icc (0 : ℝ) s₀,
      θH t ≤ t * ((S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU)) := by
    intro t ht
    have ht1 : t ≤ 1 := ht.2.trans hs₀1
    have h1 : t * CU ≤ CU := mul_le_of_le_one_left hCU ht1
    have e : θH t = t * ((S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * (t * CU))) := by
      simp only [θH, Int.natAbs_zero, pow_zero, mul_one]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) ?_) ht.1
    exact mul_nonneg (mul_nonneg hq hN2) hCI
  have hθH0 : ∀ t ∈ Set.Icc (0 : ℝ) s₀, 0 ≤ θH t := fun t ht => by
    have := ht.1
    simp only [θH]
    have : 0 ≤ (S.toContSeq).c1 (1 / 4) δI * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 := by positivity
    have : 0 ≤ t * CU := mul_nonneg ht.1 hCU
    have : 0 ≤ t * CIγ := mul_nonneg ht.1 hCI
    positivity
  have hsmallW : ∀ t ∈ Set.Icc (0 : ℝ) s₀, (S.toContSeq).c1 (1 / 2) (δI / 2 / 2) * N2 * θH t ≤ 1 / 2 := by
    intro t ht
    rw [e4]
    have ht1 : t ≤ 1 := ht.2.trans hs₀1
    have hJ0 : 0 ≤ (S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU) := by
      have := mul_nonneg (mul_nonneg hq hN2) hCI
      have : 0 ≤ 1 + 2 * CU := by linarith
      positivity
    have h2 : θH t ≤ (S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU) :=
      (hθH t ht).trans (mul_le_of_le_one_left hJ0 ht1)
    exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg hh hN2)).trans hθ
  have stepW := fun t (ht : t ∈ Set.Icc (0 : ℝ) s₀) => hwii (dataKind S) dk 𝔔 (θH t) (δI / 2) ωH (bH t) (Hx t)
    (hH t ht) hδ2 hr2 (hsmallW t ht)
  obtain ⟨ωW, hcW, -, -⟩ := stepW s₀ hX0
  obtain rfl : ωW = serW (prodW ω' ωF) := funext fun m => RWalk.ext_cubes (hcW m)
  let ωW := serW (prodW ω' ωF)
  let LW := {m : List QH // m ≠ [] ∧ m.IsChain fun q q' => (ωH q).Linked (ωH q')}
  let Wx := fun (t : ℝ) (m : LW) (Φ : Quad S N) =>
    m.1.foldr (fun q T => (Hx t q Φ).comp T) (ContinuousLinearMap.id ℂ E)
  let bW := fun (t : ℝ) (m : LW) =>
    (S.toContSeq).c1 (1 / 2) (δI / 2 / 2) ^ (m.1.length - 1) * (m.1.map (bH t)).prod
  have hW : ∀ t ∈ Set.Icc (0 : ℝ) s₀,
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (2 * θH t) 0 (δI / 2 / 2) ωW (bW t) (Wx t) := by
    intro t ht
    obtain ⟨ω'', hc'', hf'', -⟩ := stepW t ht
    have e : ω'' = ωW := funext fun m => RWalk.ext_cubes ((hc'' m).trans (hcW m).symm)
    subst e
    exact hf''
  -- B: the products of the terms of `F` and `W`
  have stepB := fun t (ht : t ∈ Set.Icc (0 : ℝ) s₀) => hwi (dataKind S) (dataKind S) (dataKind S) dk dk dk 𝔔
    (1 + 2 * (t * CU)) (2 * θH t) 0 0 (δI / 2 / 2) ωF (bF t) (Fx t) ωW (bW t) (Wx t)
    ((hF t ht).mono_rate dk0 (by linarith)) (hW t ht) hδ4 hr3 (hp0 _ hδ4)
  obtain ⟨-, ωB, hcB, -, -⟩ := stepB s₀ hX0
  obtain rfl : ωB = prodW ωF (serW (prodW ω' ωF)) := funext fun q => RWalk.ext_cubes (hcB q)
  let ωB := prodW ωF (serW (prodW ω' ωF))
  let QB := {q : (CQ ⊕ LA) × LW // (ωF q.1).Linked (ωW q.2)}
  let Bx := fun (t : ℝ) (q : QB) (Φ : Quad S N) => (Fx t q.1.1 Φ).comp (Wx t q.1.2 Φ)
  let bB := fun (t : ℝ) (q : QB) =>
    (S.toContSeq).c1 (1 / 4) (δI / 2 / 2) * (S.L : ℝ) ^ (0 : ℤ).natAbs * bF t q.1.1 * bW t q.1.2
  have hB : ∀ t ∈ Set.Icc (0 : ℝ) s₀, IsWalkFamily G (dataKind S) (dataKind S) 𝔔
      ((S.toContSeq).c1 (1 / 4) (δI / 2 / 2) * (S.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (1 + 2 * (t * CU)) * (2 * θH t))
      0 (δI / 2 / 2 / 2) ωB (bB t) (Bx t) := by
    intro t ht
    obtain ⟨-, ω'', hc'', hf'', -⟩ := stepB t ht
    have e : ω'' = ωB := funext fun q => RWalk.ext_cubes ((hc'' q).trans (hcB q).symm)
    subst e
    exact hf''.congr_params rfl (by norm_num) rfl
  -- the exponents
  let dF : CQ ⊕ LA → ℕ := Sum.elim (fun _ => 0) (fun l => l.1.length)
  let dH : QH → ℕ := fun q => 1 + dF q.1.2
  let dW : LW → ℕ := fun m => (m.1.map dH).sum
  let ex : LA ⊕ QB → ℕ := Sum.elim (fun l => l.1.length) (fun q => dF q.1.1 + dW q.1.2)
  refine ⟨Sum.elim (bA s₀) (bB s₀), ?_, ?_, ?_, ?_⟩
  · rintro (l | q)
    · exact List.length_pos_of_ne_nil l.2.1
    · exact le_add_left (LGScale.one_le_sum_of_ne_nil dH (fun q => Nat.le_add_right 1 _) q.1.2.2.1)
  · -- the terms are operators of data
    have hPA : ∀ (l : LA) Φ, PresLie G (PA s₀ l Φ) := fun l Φ =>
      presLie_foldr (fun ι => (-(s₀ : ℂ)) • Γf ι Φ) (fun ι => presLie_smul hG (hΓl ι Φ) _) l.1
    have hFx : ∀ j Φ, PresLie G (Fx s₀ j Φ) := by
      rintro (q | l) Φ
      · intro f hf c
        classical
        show ((if c ∈ Sset then ((hWDir S hM hR hD q.1 (cm c) ^ 2 : ℝ) : ℂ) else 0) • f c) ∈ G.lieC
        exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem _ ((G.mem_lieCSubmodule hG).2 (hf c)))
      · exact hPA l Φ
    have hWx : ∀ (m : LW) Φ, PresLie G (Wx s₀ m Φ) := fun m Φ =>
      presLie_foldr (fun q => Hx s₀ q Φ) (fun q => presLie_comp (presLie_smul hG (hΓ'l q.1.1 Φ) _) (hFx q.1.2 Φ))
        m.1
    rintro (l | q) Φ
    · exact hPA l Φ
    · exact presLie_comp (hFx q.1.1 Φ) (hWx q.1.2 Φ)
  · -- the family at `s₀` and its constant
    have h8 : δI / 2 / 2 / 2 = δI / 8 := by ring
    have hBs := hB s₀ hX0
    rw [h8] at hBs
    refine (((hA s₀ hX0).mono_rate dk0 (by linarith : δI / 8 ≤ δU / 2)).sumElim hBs).mono_const ?_
    have hs₀CU : s₀ * CU ≤ CU := mul_le_of_le_one_left hCU hs₀1
    have hθs := hθH s₀ hX0
    have hθs0 := hθH0 s₀ hX0
    rw [e4]
    simp only [Int.natAbs_zero, pow_zero, mul_one]
    set θJ := (S.toContSeq).c1 (1 / 4) δI * N2 * CIγ * (1 + 2 * CU)
    have ha : 0 ≤ (S.toContSeq).c1 (1 / 4) (δI / 4) * N2 := mul_nonneg hq4 hN2
    have h3 : (S.toContSeq).c1 (1 / 4) (δI / 4) * N2 * (1 + 2 * (s₀ * CU)) * (2 * θH s₀) ≤
        (S.toContSeq).c1 (1 / 4) (δI / 4) * N2 * (1 + 2 * CU) * (2 * (s₀ * θJ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) ha) (by linarith) (by linarith)
        (mul_nonneg ha (by linarith))
    have e5 : 1 / γr * (2 * CU + 2 * (1 + 2 * CU) * (S.toContSeq).c1 (1 / 4) (δI / 4) * N2 * θJ) =
        2 * (s₀ * CU) + (S.toContSeq).c1 (1 / 4) (δI / 4) * N2 * (1 + 2 * CU) * (2 * (s₀ * θJ)) := by
      rw [hs₀def]; ring
    rw [e5]
    linarith
  · -- the expansions at `s`
    intro s hs Φ hΦ Γ0 ΓJ hR0l hR0r hRJl hRJr hL0 hLJ hΓe hΓ'e
    set R := restrBonds (N := N) Sset with hRdef
    have hRR : R.comp R = R := CoreLean.WalkFamilies.restr_idem Sset
    have hid : (1 : E →L[ℂ] E) = ContinuousLinearMap.id ℂ E := rfl
    -- `P_s`
    have hGe : IsWalkExpansion (fun ι Φ => (-(s : ℂ)) • Γf ι Φ) Φ ((-(s : ℂ)) • Γ0) := fun f => by
      simpa using (hΓe f).const_smul (-(s : ℂ))
    obtain ⟨-, -, -, hexA⟩ := stepA s hs
    obtain ⟨InvF, f1, f2, hPAe⟩ := hexA Φ ((-(s : ℂ)) • Γ0) hΦ hGe
    have hPAe' : IsWalkExpansion (PA s) Φ (InvF - ContinuousLinearMap.id ℂ E) := hPAe
    have f1' : (1 + (s : ℂ) • Γ0) * InvF = 1 := by
      rw [show (1 : E →L[ℂ] E) + (s : ℂ) • Γ0 = ContinuousLinearMap.id ℂ E - (-(s : ℂ)) • Γ0 by
        rw [neg_smul, sub_neg_eq_add]; rfl]
      exact f1
    have f2' : InvF * (1 + (s : ℂ) • Γ0) = 1 := by
      rw [show (1 : E →L[ℂ] E) + (s : ℂ) • Γ0 = ContinuousLinearMap.id ℂ E - (-(s : ℂ)) • Γ0 by
        rw [neg_smul, sub_neg_eq_add]; rfl]
      exact f2
    obtain ⟨e1, e2, e3⟩ := restricted_inverse R Γ0 InvF (s : ℂ) hRR hR0l hR0r f1' f2'
    set Inv0 := R + (InvF - 1) with hInv0def
    have e1' : Inv0 = R.comp (Inv0.comp R) := e1
    have e2' : (R + (s : ℂ) • Γ0).comp Inv0 = R := e2
    have e3' : Inv0.comp (R + (s : ℂ) • Γ0) = R := e3
    -- `F_s`
    have hTe : IsWalkExpansion (fun q (_ : Quad S N) => idTerm hD Sset q) Φ R := by
      rw [hRdef, restrBonds_eq_pi]
      exact isWalkExpansion_id Sset (fun _ _ => Set.mem_univ _) Φ
    have hFe : IsWalkExpansion (Fx s) Φ Inv0 := by
      have h := IsWalkExpansion.sum hTe hPAe'
      rw [hInv0def, hid]
      exact h
    have hRInv : R.comp Inv0 = Inv0 := by
      rw [e1', ← ContinuousLinearMap.comp_assoc, hRR]
    have hInv₀ : ∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv0 μ c ∈ G.lieC) ∧
        (R + (s : ℂ) • Γ0) (Inv0 μ) = R μ ∧ Inv0 ((R + (s : ℂ) • Γ0) μ) = R μ := by
      intro μ hμ
      have h2 : (R + (s : ℂ) • Γ0) (Inv0 μ) = R μ := by rw [← ContinuousLinearMap.comp_apply, e2']
      have h3 : Inv0 ((R + (s : ℂ) • Γ0) μ) = R μ := by rw [← ContinuousLinearMap.comp_apply, e3']
      refine ⟨fun c => ?_, h2, h3⟩
      have hRI : R (Inv0 μ) = Inv0 μ := by rw [← ContinuousLinearMap.comp_apply, hRInv]
      have h4 : Inv0 μ = R μ - (s : ℂ) • Γ0 (Inv0 μ) := by
        rw [add_apply, smul_apply, hRI] at h2
        rw [← h2]
        abel
      rw [h4, Pi.sub_apply, Pi.smul_apply]
      exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).sub_mem
        ((G.mem_lieCSubmodule hG).2 (restrBonds_mem_lieC Sset hμ c))
        ((G.lieCSubmodule hG).smul_mem _ ((G.mem_lieCSubmodule hG).2 (hL0 _ c))))
    -- `H_s`, `W_s`, `B_s`
    have hK1e : IsWalkExpansion (fun κ Φ => (-(s : ℂ)) • Γ'f κ Φ) Φ ((-(s : ℂ)) • ΓJ) := fun f => by
      simpa using (hΓ'e f).const_smul (-(s : ℂ))
    obtain ⟨-, -, -, -, hexH⟩ := stepH s hs
    have hHe := hexH Φ ((-(s : ℂ)) • ΓJ) Inv0 hΦ hK1e hFe
    obtain ⟨-, -, -, hexW⟩ := stepW s hs
    obtain ⟨Pop, hP1, hP2, hWe⟩ := hexW Φ (((-(s : ℂ)) • ΓJ).comp Inv0) hΦ hHe
    obtain ⟨-, -, -, -, hexB⟩ := stepB s hs
    have hBe := hexB Φ Inv0 (Pop - ContinuousLinearMap.id ℂ E) hΦ hFe hWe
    -- the inverse of `1_S + sΓ`
    have hRDl : R.comp ((s : ℂ) • ΓJ) = (s : ℂ) • ΓJ := by rw [ContinuousLinearMap.comp_smul, hRJl]
    have hRDr : ((s : ℂ) • ΓJ).comp R = (s : ℂ) • ΓJ := by rw [ContinuousLinearMap.smul_comp, hRJr]
    have hDlie : ∀ ν c, ((s : ℂ) • ΓJ) ν c ∈ G.lieC := fun ν c => by
      rw [smul_apply, Pi.smul_apply]
      exact (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).smul_mem _ ((G.mem_lieCSubmodule hG).2 (hLJ ν c)))
    have hneg : -(((s : ℂ) • ΓJ).comp Inv0) = ((-(s : ℂ)) • ΓJ).comp Inv0 := by
      rw [neg_smul, ContinuousLinearMap.neg_comp]
    have hP1' : (ContinuousLinearMap.id ℂ E - (-(((s : ℂ) • ΓJ).comp Inv0))).comp Pop =
        ContinuousLinearMap.id ℂ E := by rw [hneg]; exact hP1
    have hP2' : Pop.comp (ContinuousLinearMap.id ℂ E - (-(((s : ℂ) • ΓJ).comp Inv0))) =
        ContinuousLinearMap.id ℂ E := by rw [hneg]; exact hP2
    obtain ⟨g1, g2⟩ := inv_perturb_restricted hG R ((s : ℂ) • ΓJ) (R + (s : ℂ) • Γ0) Inv0 Pop hRR hRDl hRDr hDlie
      e1' hInv₀ hP1' hP2'
    refine ⟨Inv0.comp Pop, g1, fun μ hμ => ?_, fun f => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := g2 μ hμ
      rw [smul_add, ← add_assoc]
      exact ⟨a1, a2, a3⟩
    · -- the terms at `s` are the terms at `s₀` times `(s/s₀)^{e}`
      set r : ℂ := ((s * γr : ℝ) : ℂ) with hrdef
      have hrs : ∀ X : E →L[ℂ] E, (-(s : ℂ)) • X = r • ((-(s₀ : ℂ)) • X) := fun X => by
        rw [smul_smul]
        congr 1
        have hγC : (γr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ0.ne'
        rw [hrdef, hs₀def]
        push_cast
        field_simp
      have hPA : ∀ (l : LA) Φ', PA s l Φ' = r ^ l.1.length • PA s₀ l Φ' := fun l Φ' => by
        show l.1.foldr (fun ι T => ((-(s : ℂ)) • Γf ι Φ').comp T) (ContinuousLinearMap.id ℂ E) = _
        simp only [hrs]
        rw [LGScale.foldr_smul (fun _ => r) (fun ι => (-(s₀ : ℂ)) • Γf ι Φ')]
        congr 1
        simp
      have hFx : ∀ j Φ', Fx s j Φ' = r ^ dF j • Fx s₀ j Φ' := by
        rintro (q | l) Φ'
        · simp [Fx, dF]
        · exact hPA l Φ'
      have hHx : ∀ q Φ', Hx s q Φ' = r ^ dH q • Hx s₀ q Φ' := fun q Φ' => by
        show ((-(s : ℂ)) • Γ'f q.1.1 Φ').comp (Fx s q.1.2 Φ') = r ^ (1 + dF q.1.2) • _
        rw [hrs, hFx, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, pow_add, pow_one]
      have hWx : ∀ m Φ', Wx s m Φ' = r ^ dW m • Wx s₀ m Φ' := fun m Φ' => by
        show m.1.foldr (fun q T => (Hx s q Φ').comp T) (ContinuousLinearMap.id ℂ E) = _
        simp only [hHx]
        rw [LGScale.foldr_smul (fun q => r ^ dH q) (fun q => Hx s₀ q Φ'), LGScale.prod_map_pow]
      have hBx : ∀ q Φ', Bx s q Φ' = r ^ (dF q.1.1 + dW q.1.2) • Bx s₀ q Φ' := fun q Φ' => by
        show (Fx s q.1.1 Φ').comp (Wx s q.1.2 Φ') = _
        rw [hFx, hWx, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, ← pow_add]
      have hterm : ∀ l, (((s * γr) ^ ex l : ℝ) : ℂ) • Sum.elim (PA s₀) (Bx s₀) l Φ f =
          Sum.elim (PA s) (Bx s) l Φ f := by
        rintro (l | q)
        · show _ = PA s l Φ f
          rw [hPA, smul_apply, Complex.ofReal_pow]
          rfl
        · show _ = Bx s q Φ f
          rw [hBx, smul_apply, Complex.ofReal_pow]
          rfl
      have hU := (IsWalkExpansion.sum hPAe' hBe) f
      have hop : InvF - ContinuousLinearMap.id ℂ E + Inv0.comp (Pop - ContinuousLinearMap.id ℂ E) =
          Inv0.comp Pop - R := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, hInv0def, ← hid]
        abel
      rw [hop] at hU
      change HasSum (fun l => (((s * γr) ^ ex l : ℝ) : ℂ) • Sum.elim (PA s₀) (Bx s₀) l Φ f) _
      simp only [hterm]
      exact hU

end WalkFamilies
end CoreLean

end
