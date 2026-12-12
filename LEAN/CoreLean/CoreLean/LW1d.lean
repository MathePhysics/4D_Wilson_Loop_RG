import CoreLean.LW1c

/-! # `lem:landau-walks` on one sequence

BALABAN_CORE.tex, `lem:landau-walks` (l. 10221–10236), on one sequence, for families with the constants of
`lem:walk-structure` (`G`, `(B'_w, 1, ¼δ₀)`), `lem:divergence-walks` (`s ↦ Gf_s`, `(C_G, 1, 2^{-10}δ₀)`) and
`lem:vertex-walks`(ii) (`A ↦ 𝔰_A`, `(C_vxγ, -1, 2^{-15}δ₀)`), with the condition on `θ_γ` repaired
(`c₁(½, 2^{-17}δ₀)`, FINDINGS 9 Dec, 06:57) and, in (iii), the invertibility of the compression of `Δ_𝖺` on `D`
(`thm:propagators`(i), which the core uses at the configurations of `thm:walks`) as a hypothesis.
(iii): `(ℛ_ι)` is an expansion of `G∘f∘𝔰 = GΔ'_π`; by `lem:walk-expansion-product`(ii) `1 - GΔ'_π` has an inverse
`Inv`; `cinv_perturb` gives the invertibility of the compression of `Δ_𝖺 - Δ'_π` and `G_π = Inv·G`, so that
`G + (Inv - 1)G = G_π`, `(Inv - 1)G = G_π - G`, and the same after `f`.
* `lw_iii_eq`, `landau_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity CompressedInverse

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`G_π = (1 - GΔ'_π)^{-1}G`**: the invertibility and the two identities of (iii). -/
theorem lw_iii_eq (hG : G.LieInput) (D : Set Fine) (Φ : Quad S N) (sA : F1 →L[ℂ] E3)
    (hKG : IsUnit (ckern (SequenceOperators.piF1 hG D)
      (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S))))
    (hsA : ∀ A, fSource Φ.U (sA A) = deltaPiD hG D Φ A) (Inv : F1 →L[ℂ] F1)
    (h1 : (ContinuousLinearMap.id ℂ F1 - (LinearMap.toContinuousLinearMap
      (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) ∘ₗ
        fSource Φ.U)).comp sA).comp Inv = ContinuousLinearMap.id ℂ F1)
    (h2 : Inv.comp (ContinuousLinearMap.id ℂ F1 - (LinearMap.toContinuousLinearMap
      (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) ∘ₗ
        fSource Φ.U)).comp sA) = ContinuousLinearMap.id ℂ F1) :
    IsUnit (ckern (SequenceOperators.piF1 hG D)
      (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
        deltaPiD hG D Φ)) ∧
    gpiD hG D Φ = (Inv : F1 →ₗ[ℂ] F1) *
      SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) := by
  set Δ := SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S)
  set P := SequenceOperators.piF1 hG D
  have hT : ∀ A, ((LinearMap.toContinuousLinearMap
      (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) ∘ₗ
        fSource Φ.U)).comp sA) A = (cinv P Δ * deltaPiD hG D Φ) A := fun A => by
    show cinv P Δ (fSource Φ.U (sA A)) = cinv P Δ (deltaPiD hG D Φ A)
    rw [hsA]
  have h1' : (1 - cinv P Δ * deltaPiD hG D Φ) * (Inv : F1 →ₗ[ℂ] F1) = 1 := LinearMap.ext fun A => by
    have := congrArg (fun T : F1 →L[ℂ] F1 => T A) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      hT] at this
    simpa using this
  have h2' : (Inv : F1 →ₗ[ℂ] F1) * (1 - cinv P Δ * deltaPiD hG D Φ) = 1 := LinearMap.ext fun A => by
    have := congrArg (fun T : F1 →L[ℂ] F1 => T A) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      hT] at this
    simpa using this
  exact cinv_perturb (fun A => SequenceOperators.piF1_idem hG D A) hKG h1' h2'

/-- **`lem:landau-walks`** on one sequence. -/
theorem landau_perS (hG : G.LieInput) (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δ₀ γ : ℝ}
    (hδ₀ : 0 < δ₀)
    (hr : ∀ k : ℕ, k ≤ 18 → (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ k) ≤ RM ∧ (S.toContSeq).r1 (1 / 2) (δ₀ / 2 ^ k) ≤ RM ∧
      4 * Real.log S.L ≤ δ₀ / 2 ^ k * RM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Bw' CG Cvx : ℝ} {IW IW' IV : Type}
    {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → F1 →L[ℂ] F1}
    {ωW' : IW' → RWalk hD RW} {bW' : IW' → ℝ} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    {ωV : IV → RWalk hD RW} {bV : IV → ℝ} {KV : IV → Quad S N → F1 →L[ℂ] E3}
    (hW : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Bw' 1 (δ₀ / 4) ωW bW KW)
    (hW' : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) ωW' bW' KW')
    (hV : IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) ωV bV KV) :
    let θγ := (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG * Cvx * γ
    (S.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) * countN2 S.L RW * θγ ≤ 1 / 2 →
    let θπ := 2 * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θγ * Bw'
    let θπ' := 2 * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θγ * CG
    let JR := {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)}
    let KR := fun (t : JR) (Φ : Quad S N) => (KW' t.1.1 Φ).comp (KV t.1.2 Φ)
    let ωRc := fun t : JR => (ωW' t.1.1).cubes ++ (ωV t.1.2).cubes
    let Rchain := fun l : List JR => l ≠ [] ∧ l.IsChain fun t t' => (ωV t.1.2).Linked (ωW' t'.1.1)
    let JP := {w : List JR × IW // Rchain w.1 ∧ (w.1.getLast?.elim True fun t => (ωV t.1.2).Linked (ωW w.2))}
    let JP' := {w : List JR × IW' // Rchain w.1 ∧ (w.1.getLast?.elim True fun t => (ωV t.1.2).Linked (ωW' w.2))}
    let prodR := fun (l : List JR) (Φ : Quad S N) => l.foldr (fun t T => (KR t Φ).comp T) (ContinuousLinearMap.id ℂ F1)
    -- (i)
    (∃ ωR : JR → RWalk hD RW, (∀ t, (ωR t).cubes = ωRc t) ∧
      ∃ bR : JR → ℝ, IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 θγ 0 (δ₀ / 2 ^ 16) ωR bR KR) ∧
    -- (ii)
    (∃ ω₁ : IW ⊕ JP → RWalk hD RW,
      (∀ i, (ω₁ i).cubes = Sum.elim (fun w => (ωW w).cubes)
        (fun w => (w.1.1.map ωRc).flatten ++ (ωW w.1.2).cubes) i) ∧
      (∃ b₁ : IW ⊕ JP → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Bw' + θπ) 1 (δ₀ / 2 ^ 18) ω₁ b₁
        (Sum.elim (fun w Φ => KW w Φ) (fun w Φ => (prodR w.1.1 Φ).comp (KW w.1.2 Φ)))) ∧
      ∃ b₂ : JP → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 θπ 1 (δ₀ / 2 ^ 18) (fun w => ω₁ (Sum.inr w)) b₂
        (fun w Φ => (prodR w.1.1 Φ).comp (KW w.1.2 Φ))) ∧
    (∃ ω₂ : IW' ⊕ JP' → RWalk hD RW,
      (∀ i, (ω₂ i).cubes = Sum.elim (fun w => (ωW' w).cubes)
        (fun w => (w.1.1.map ωRc).flatten ++ (ωW' w.1.2).cubes) i) ∧
      ∃ b₂ : IW' ⊕ JP' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CG + θπ') 1 (δ₀ / 2 ^ 18) ω₂ b₂
        (Sum.elim (fun w Φ => KW' w Φ) (fun w Φ => (prodR w.1.1 Φ).comp (KW' w.1.2 Φ)))) ∧
    -- (iii)
    ∀ (D : Set Fine) (Φ : Quad S N) (sA : F1 →L[ℂ] E3), Admissible hD RW 𝔔 Set.univ Φ →
      let Gv := SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S)
      IsUnit (ckern (SequenceOperators.piF1 hG D)
        (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S))) →
      IsWalkExpansion KW Φ (LinearMap.toContinuousLinearMap Gv) →
      IsWalkExpansion KW' Φ (LinearMap.toContinuousLinearMap (Gv ∘ₗ fSource Φ.U)) →
      IsWalkExpansion KV Φ sA → (∀ A, fSource Φ.U (sA A) = deltaPiD hG D Φ A) →
      IsUnit (ckern (SequenceOperators.piF1 hG D)
        (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
          deltaPiD hG D Φ)) ∧
      IsWalkExpansion (Sum.elim (fun w Φ => KW w Φ) (fun (w : JP) Φ => (prodR w.1.1 Φ).comp (KW w.1.2 Φ))) Φ
        (LinearMap.toContinuousLinearMap (gpiD hG D Φ)) ∧
      IsWalkExpansion (fun (w : JP) Φ => (prodR w.1.1 Φ).comp (KW w.1.2 Φ)) Φ
        (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv)) ∧
      IsWalkExpansion (Sum.elim (fun w Φ => KW' w Φ) (fun (w : JP') Φ => (prodR w.1.1 Φ).comp (KW' w.1.2 Φ))) Φ
        (LinearMap.toContinuousLinearMap (gpiD hG D Φ ∘ₗ fSource Φ.U)) := by
  intro θγ hθ θπ θπ' JR KR ωRc Rchain JP JP' prodR
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have hle : ∀ k l : ℕ, k ≤ l → δ₀ / 2 ^ l ≤ δ₀ / 2 ^ k := fun k l hkl =>
    div_le_div_of_nonneg_left hδ₀.le (by positivity) (pow_le_pow_right₀ (by norm_num) hkl)
  obtain ⟨ωR, hcR, ⟨bR, hRf⟩, hRx⟩ := lw_R (G := G) h28 hsep β hδ₀ (hr 15 (by norm_num)).1
    (hr 15 (by norm_num)).2.2 hW' hV
  have hW17 := hW.mono_rate sk1.nonneg (show δ₀ / 2 ^ 17 ≤ δ₀ / 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact hle 2 17 (by norm_num))
  have hW'17 := hW'.mono_rate dk.nonneg (hle 10 17 (by norm_num))
  obtain ⟨ω₁, hc₁, hf₁, hf₂, hx₁⟩ := lw_series_prod (G := G) h28 hsep β hδ₀ (hr 17 (by norm_num)).1
    (hr 17 (by norm_num)).2.1 (hr 17 (by norm_num)).2.2 hcR hRf hθ sk1 hW17
  obtain ⟨ω₂, hc₂, hf₂', -, hx₂⟩ := lw_series_prod (G := G) h28 hsep β hδ₀ (hr 17 (by norm_num)).1
    (hr 17 (by norm_num)).2.1 (hr 17 (by norm_num)).2.2 hcR hRf hθ dk hW'17
  refine ⟨⟨ωR, hcR, bR, hRf⟩, ⟨ω₁, hc₁, hf₁, hf₂⟩, ⟨ω₂, hc₂, hf₂'⟩, ?_⟩
  intro D Φ sA hΦ Gv hKG hWx hW'x hVx hsA
  have hRx' := hRx Φ _ sA hΦ hW'x hVx
  obtain ⟨Inv, h1, h2, hxp, hxu⟩ := hx₁ Φ _ _ hΦ hRx' hWx
  obtain ⟨Inv', h1', h2', -, hxu'⟩ := hx₂ Φ _ _ hΦ hRx' hW'x
  obtain ⟨hU, hGπ⟩ := lw_iii_eq hG D Φ sA hKG hsA Inv h1 h2
  obtain ⟨-, hGπ'⟩ := lw_iii_eq hG D Φ sA hKG hsA Inv' h1' h2'
  refine ⟨hU, ?_, ?_, ?_⟩
  · convert hxu using 1
    refine ContinuousLinearMap.ext fun A => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', hGπ, Module.End.mul_apply]
    abel
  · convert hxp using 1
    refine ContinuousLinearMap.ext fun A => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply, hGπ, Module.End.mul_apply]
    rfl
  · convert hxu' using 1
    refine ContinuousLinearMap.ext fun A => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, hGπ',
      Module.End.mul_apply]
    abel

end WalkFamilies
end CoreLean

end
