module

public import CoreLean.US12d

@[expose] public section

/-! # `lem:unit-second-entry`, US13: part (iii) on one sequence

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (iii): `x + Γ_S(𝐔, 𝐉) = (x + Γ_S(𝐔, 0)) + (Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0))`;
the family of `(x + Γ_S(𝐔, 0))^{-1}` of `lem:unit-inverse-walks`(iv) and that of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` of (ii) give the
family of `(x + Γ_S(𝐔, 𝐉))^{-1}` on the `𝔤^c`-valued functions on `S` (`second_iii_core`). The hypotheses of
`second_iii_core` on the perturbation: `Γ_S` takes values in `𝔤^c` (`gammaS_mem_lieC`: its values at `b ∈ S` are
combinations of the basis of `𝔤`), and an operator expanded by a family whose terms are restricted to `S` on both sides
is restricted to `S` on both sides (`restr_of_expansion`).
* `gammaS_mem_lieC`, `restr_of_expansion`, `second_iii_perS`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks

open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Γ_S` takes values in `𝔤^c`.** -/
lemma gammaS_mem_lieC {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    (μ : LBond (oldSeq S n) → Mat) (c : LBond (oldSeq S n)) :
    GammaS hG S n ΩD U J σ Sb μ c ∈ G.lieC := by
  rw [← GaugeGroup.mem_lieCSubmodule hG]
  show GammaSL hG S n ΩD U J σ Sb μ c ∈ GaugeGroup.lieCSubmodule hG
  unfold GammaSL
  simp only [LinearMap.pi_apply]
  split_ifs with hc
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ ((GaugeGroup.mem_lieCSubmodule hG).2
      (GaugeGroup.lie_subset_lieC (hsBasis hG a : ↥(lieSub hG)).2))
  · exact zero_mem _

omit [NeZero N] in
/-- **An operator expanded by terms restricted on both sides is restricted on both sides.** -/
lemma restr_of_expansion {S : SeqDom} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : Type*}
    {K : I → Quad S N → E →L[ℂ] E} {Φ : Quad S N} (R A : E →L[ℂ] E)
    (hK : ∀ ι, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) (h : IsWalkExpansion K Φ A) :
    R.comp A = A ∧ A.comp R = A := by
  refine ⟨ContinuousLinearMap.ext fun f => ?_, ContinuousLinearMap.ext fun f => ?_⟩
  · have h1 := (h f).map R R.continuous
    have e : (fun ι => R (K ι Φ f)) = fun ι => K ι Φ f := funext fun ι => by
      rw [← ContinuousLinearMap.comp_apply, (hK ι).1]
    simp only [Function.comp_def] at h1
    rw [e] at h1
    exact h1.unique (h f)
  · have h1 := h (R f)
    have e : (fun ι => K ι Φ (R f)) = fun ι => K ι Φ f := funext fun ι => by
      rw [← ContinuousLinearMap.comp_apply, (hK ι).2]
    rw [e] at h1
    exact h1.unique (h f)

variable {S : SeqDom} {n : ℕ}

local notation "Dat" => (LBond (oldSeq S n) → Mat)

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

/-- **Part (iii) on one sequence** from the family of (ii) and that of `(x + Γ_S(𝐔, 0))^{-1}`. -/
theorem second_iii_perS {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    (hD : GridDirichlet (T) hM hR (Set.univ : Set (Tor (ellT (T).L (T).mT)))) {RW : ℕ} (h28 : 28 ≤ (T).L)
    (hsep : 27 * ((20 + 2 * RW) * (T).L) ≤ (T).R) (hRM : (T).L ≤ (T).R * (T).L ^ (T).mM)
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {θ₁ C₀ δ γr : ℝ} (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (hγr : 0 ≤ γr)
    (hr1 : ((T).toContSeq).r1 (1 / 4) δ ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hr2 : ((T).toContSeq).r1 (1 / 2) (δ / 2 / 2) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hr3 : ((T).toContSeq).r1 (1 / 4) (δ / 2 / 2) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    (hθ : ((T).toContSeq).c1 (1 / 2) (δ / 2 / 2) * countN2 (T).L RW *
      (((T).toContSeq).c1 (1 / 4) δ * ((T).L : ℝ) ^ (0 : ℤ).natAbs * countN2 (T).L RW * θ₁ * C₀) ≤ 1 / 2)
    (hsm : ((T).toContSeq).c1 (1 / 4) (δ / 2 / 2) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * countN2 (T).L RW * C₀ *
      (2 * (((T).toContSeq).c1 (1 / 4) δ * ((T).L : ℝ) ^ (0 : ℤ).natAbs * countN2 (T).L RW * θ₁ * C₀)) ≤ C₀)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)))
    {I₁ : Type} {ω₁ : I₁ → RWalk hD RW} {b₁ : I₁ → ℝ} {K₁ : I₁ → Quad T N → Dat →L[ℂ] Dat}
    (hK₁ : IsWalkFamily G (dataKind T) (dataKind T) 𝔔 θ₁ 0 δ ω₁ b₁ K₁)
    (hK₁R : ∀ ι Φ, (restrS S n Sb).comp (K₁ ι Φ) = K₁ ι Φ ∧ (K₁ ι Φ).comp (restrS S n Sb) = K₁ ι Φ)
    {J₀ : Type} {ω₀ : J₀ → RWalk hD RW} {b₀ : J₀ → ℝ} {K₀ : ℝ → J₀ → Quad T N → Dat →L[ℂ] Dat}
    (hK₀ : ∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 C₀ 0 δ ω₀ b₀ (K₀ x))
    (hc₀ : ∀ j Φ, ContinuousOn (fun x => K₀ x j Φ) (Set.Icc 0 γr))
    {rM : ℝ} (good : Quad T N → Prop) (goodσ : Quad T N → CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n → Prop)
    (hP : ∀ Φ, good Φ → Admissible hD RW 𝔔 Set.univ Φ)
    (hDx : ∀ Φ, good Φ → ∀ σ, goodσ Φ σ → IsWalkExpansion K₁ Φ
      (GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb))
    (hI₀ : ∀ Φ, good Φ → ∀ σ, goodσ Φ σ → ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : Dat →L[ℂ] Dat,
      Inv = (restrS S n Sb).comp (Inv.comp (restrS S n Sb)) ∧
      (∀ μ : Dat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
        ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U 0 σ Sb) (Inv μ) = restrS S n Sb μ ∧
        Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U 0 σ Sb) μ) = restrS S n Sb μ) ∧
      IsWalkExpansion (K₀ x) Φ Inv) :
    -- the family: the terms of `(x + Γ_S(𝐔, 0))^{-1}` and their products with the chains of `-Γ'·(x + Γ_S(𝐔, 0))^{-1}`
    let ωS := serW (prodW ω₁ ω₀)
    let Kx := fun x : ℝ => Sum.elim (K₀ x) (prodK (ω := ω₀) (ω' := ωS) (K₀ x)
      (serK (ω := prodW ω₁ ω₀) (prodK (ω := ω₁) (ω' := ω₀) (fun ι Φ => -K₁ ι Φ) (K₀ x))))
    ∃ b : J₀ ⊕ ProdIdx ω₀ ωS → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (2 * C₀) 0 (δ / 2 / 2 / 2)
        (Sum.elim ω₀ (prodW ω₀ ωS)) b (Kx x)) ∧
      (∀ j Φ, ContinuousOn (fun x => Kx x j Φ) (Set.Icc 0 γr)) ∧
      ((∀ ι Φ, PresLie G (K₁ ι Φ)) → (∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K₀ x j Φ)) →
        ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (Kx x j Φ)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, good Φ → ∀ σ, goodσ Φ σ → ∃ Inv : Dat →L[ℂ] Dat,
        Inv = (restrS S n Sb).comp (Inv.comp (restrS S n Sb)) ∧
        (∀ μ : Dat, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) (Inv μ) = restrS S n Sb μ ∧
          Inv (((x : ℂ) • restrS (N := N) S n Sb + GammaS hG S n Set.univ Φ.U Φ.J σ Sb) μ) = restrS S n Sb μ) ∧
        IsWalkExpansion (Kx x) Φ Inv := by
  intro ωS Kx
  obtain ⟨b, hfam, hcont, hpres, hx⟩ := second_iii_core hG h28 hsep hRM hδ hC₀ hr1 hr2 hr3 hθ hsm hK₁
    (Set.Icc (0 : ℝ) γr) (Set.left_mem_Icc.2 hγr) hK₀ hc₀
  refine ⟨b, hfam, hcont, hpres, fun x hxX Φ hΦ σ hσ => ?_⟩
  obtain ⟨Inv₀, hI0R, hI0, hI0x⟩ := hI₀ Φ hΦ σ hσ x hxX
  set R := restrS (N := N) S n Sb
  set Dop := GammaS hG S n Set.univ Φ.U Φ.J σ Sb - GammaS hG S n Set.univ Φ.U 0 σ Sb
  have hRD := restr_of_expansion R Dop (hK₁R · Φ) (hDx Φ hΦ σ hσ)
  have hlie : ∀ ν c, Dop ν c ∈ G.lieC := fun ν c => by
    rw [← GaugeGroup.mem_lieCSubmodule hG]
    show (GammaS hG S n Set.univ Φ.U Φ.J σ Sb ν - GammaS hG S n Set.univ Φ.U 0 σ Sb ν) c ∈ _
    rw [Pi.sub_apply]
    exact Submodule.sub_mem _ ((GaugeGroup.mem_lieCSubmodule hG).2 (gammaS_mem_lieC hG S n _ _ _ σ Sb ν c))
      ((GaugeGroup.mem_lieCSubmodule hG).2 (gammaS_mem_lieC hG S n _ _ _ σ Sb ν c))
  obtain ⟨Inv, h1, h2, h3⟩ := hx x hxX Φ (hP Φ hΦ) R Dop ((x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb) Inv₀
    (restrS_idem S n Sb) hRD.1 hRD.2 hlie (hDx Φ hΦ σ hσ) hI0R hI0 hI0x
  have e : (x : ℂ) • R + GammaS hG S n Set.univ Φ.U 0 σ Sb + Dop =
      (x : ℂ) • R + GammaS hG S n Set.univ Φ.U Φ.J σ Sb := by
    simp only [Dop]
    abel
  refine ⟨Inv, h1, fun μ hμ => ?_, h3⟩
  obtain ⟨a1, a2, a3⟩ := h2 μ hμ
  refine ⟨a1, (DFunLike.congr_fun e (Inv μ)).symm.trans a2, ?_⟩
  have e' := congrArg Inv (DFunLike.congr_fun e μ)
  exact e'.symm.trans a3

end WalkFamilies
end CoreLean

end
