module

public import CoreLean.UnitInverseIV10

@[expose] public section

/-! # `lem:unit-inverse-walks`: the facts at the pairs, (i), and (ii)

BALABAN_CORE.tex, l. 10740–10766, on the torus. `UIPairFacts` collects what (i) gives at one pair: `gamOf S_□ F'_□` is a
two-sided inverse of `F'_□` on `S_□`, inverts `F^U_□` on the `𝔤^c`-valued functions, `eq:unit-local-positivity` holds,
and the entries are at most `2√Nγ_f^{-1}e^{-θd}`. `uip_facts` derives them from `unit_inverse_pair` for every rate
`θ ≤ θ(x)` (the rate of the local inverse at `x`). `uip_i_ii` proves (i) and (ii) of the statement from the facts at
the pairs: `Γ^U_□ = gamU 𝔔'_Γ R_W S_□ F'_□`, the families of `unit_inverse_ii` restricted to `𝒟_n`
(`IsWalkFamily.embed`), and the continuity in `x` (`gamOf_continuousOn`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing MultiscaleAverages RetainedGauge
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- `√N(2/γ)e^{-θ'd}z ≤ (2√N/γ)e^{-θd}z` for `θ ≤ θ'`. -/
lemma aux_entry (s γ θ θ' d z : ℝ) (hs : 0 ≤ s) (hγ : 0 < γ) (hθ : θ ≤ θ') (hd : 0 ≤ d) (hz : 0 ≤ z) :
    s * (2 / γ * Real.exp (-(θ' * d))) * z ≤ 2 * s / γ * Real.exp (-(θ * d)) * z := by
  have h1 : Real.exp (-(θ' * d)) ≤ Real.exp (-(θ * d)) := Real.exp_le_exp.mpr (by nlinarith)
  have e : s * (2 / γ * Real.exp (-(θ' * d))) * z = 2 * s / γ * Real.exp (-(θ' * d)) * z := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hz

/-- **The facts of (i) at a pair**: `gamOf S_□ F'_□` inverts `F'_□` on `S_□`, inverts `F^U_□` on the `𝔤^c`-valued
functions, `eq:unit-local-positivity` holds, and the entries are at most `2√Nγ_f^{-1}e^{-θd}`. -/
def UIPairFacts {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (Sq : Cube S hM hR → Set (LBond S))
    (Gs : Cube S hM hR → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (x γf θ : ℝ) (q : Cube S hM hR) (Φ : Quad S N) : Prop :=
  (FSqG hG (Sq q) (Gs q Φ) x).comp (gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x)) = restrBonds (Sq q) ∧
  (gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x)).comp (FSqG hG (Sq q) (Gs q Φ) x) = restrBonds (Sq q) ∧
  gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x) =
    (gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x)).comp (restrBonds (Sq q)) ∧
  gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x) =
    (restrBonds (Sq q)).comp (gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x)) ∧
  (∀ μ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) →
    (∀ c, gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x) μ c ∈ G.lieC) ∧
    FU (Sq q) (Gs q Φ) x (gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x) μ) = restrBonds (Sq q) μ ∧
    gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x) (FU (Sq q) (Gs q Φ) x μ) = restrBonds (Sq q) μ) ∧
  (∀ μ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ Sq q → μ c = 0) →
    3 / 4 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ Sq q),
      ntr ((μ c).conjTranspose * FU (Sq q) (Gs q Φ) x μ c)).re) ∧
  ∀ c c' Z, ‖entry (gamOf (Sq q) (FSqG hG (Sq q) (Gs q Φ) x)) c c' Z‖ ≤
    2 * Real.sqrt N / γf * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖

/-- **(i) at a pair of the statement** (`unit_inverse_pair`, with a rate `θ ≤ θ(x)`). -/
theorem uip_facts (hGc : IsClosed G.mats) (hcomp : G.carrier ≤ G.complexified) (S : SeqDom) (n : ℕ)
    (hn : n < S.k) {mw : ℕ} (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX KΓ : ℕ} (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX)
    (hKW : KΓ ≤ RW) (hsep : 27 * ((20 + 2 * RW) * (walkSeq S n mw hmw hC).L) ≤ (walkSeq S n mw hmw hC).R)
    {ccube cE cGam cGam' : ℝ} (hcG' : 0 < cGam') (hc32 : cGam' ≤ 1 / 32)
    {CU δU aw : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU) (haw : 0 < aw) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)}
    (h𝔔loc : IsLocalDomains G (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam))
    (hK : IsWalkFamily G (dataKind _) (dataKind _) (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam)
      CU 0 δU ω b K)
    (hindep : ∀ ι (Φ Φ' : Quad (walkSeq S n mw hmw hC) N), Φ.U = Φ'.U → K ι Φ = K ι Φ')
    (hπK : ∀ ι Φ, (projD hG (walkSeq S n mw hmw hC)).comp (K ι Φ) = K ι Φ)
    {rM r : ℝ} (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    (hexpU : ∀ Φ, Admissible hD RW (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) Set.univ Φ →
      WalkConfig G (walkSeq S n mw hmw hC) ΩD aw Φ.U →
      (∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
        σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
          (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) ∧
      ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
        (σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
          (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)) →
        IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U 0 σ Sb))
    (q : Cube (walkSeq S n mw hmw hC) hM hR)
    (hlong : ∀ ι, ¬ (ω ι).X ⊆ enl q KΓ → ∀ Φ, Admissible hD RW
        (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) (ω ι).X Φ →
      ∀ c ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0},
      ∀ c' ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0}, ∀ Z,
        ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * ((walkSeq S n mw hmw hC).L : ℝ) ^
          (walkSeq S n mw hmw hC).mM)) * Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    (hTL : TrivLandau hG (oldSeq S n) ΩD) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) {γf : ℝ} (hγf : 0 < γf) (hγf1 : γf ≤ 1)
    (hlow : ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = RelativeAverage.oneC →
      σ.cset = Finset.univ.filter (· ∈ cO S n) → (∀ b ∈ bStarO S n, b ∈ σ.bStar) →
      ∀ μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lie) →
        γf * ∑ b ∈ Finset.univ.filter (· ∈ bStarO S n), hs2 (formOfDataL S n Sb μ b.1 b.2) ≤
          (wpair (fun _ : LBond (oldSeq S n) => (1 : ℂ)) μ
            (GammaS hG S n ΩD RelativeAverage.oneC 0 σ Sb μ)).re)
    {t₀ : ℝ} (ht₀ : 1 < t₀) (hthr : t₀ * (36 * cGam') ≤ min ccube (min cE cGam))
    (hsmT : 4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) δU * (Real.sqrt N * (2 * (countND RW * CU) / t₀)) ≤
      γf / 8)
    (hsmE : 4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (δU / 2) * (Real.sqrt N * (countND RW * CU *
      Real.exp (-(11 * δU * ((walkSeq S n mw hmw hC).L : ℝ) ^ (walkSeq S n mw hmw hC).mM)))) ≤ γf / 8)
    (hr1 : ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 2) (δU / 2) ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hr2 : ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 2) δU ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hqn : (q.1 : ℕ) = n) {x : ℝ} (hx : 0 ≤ x)
    (Φ : Quad (walkSeq S n mw hmw hC) N)
    (hΦ : Admissible hD RW (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam')
      (enl q (RW + 9)) Φ) {θ : ℝ}
    (hθ : θ ≤ min (δU / 4) (min (δU / 2) (γf * δU / (6 * ((x + Real.sqrt N * (countND RW * CU)) + (x + 1)) *
      (4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (δU / 2)))))) :
    UIPairFacts hG (fun q => {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0})
      (fun q Φ => ∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x γf θ q Φ := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := unit_inverse_pair hG hGc hcomp S n hn hmw hC hD hRW0 hRWX hKW hsep hcG' hc32
    hCU hδU haw h𝔔loc hK hindep hπK Sb hSb hexpU q hlong hTL hh hm hLog hrM hrMG hγf hγf1 hlow ht₀ hthr hsmT hsmE
    hr1 hr2 hq hqn hx Φ hΦ
  refine ⟨p1, p2, p3, p4, p5, fun μ hμ h0 => by convert p6 μ hμ h0 using 4, fun c c' Z => (p7 c c' Z).trans
    (aux_entry _ _ _ _ _ _ (Real.sqrt_nonneg _) hγf hθ ((walkSeq S n mw hmw hC).dF_nonneg _ _) (norm_nonneg _))⟩

/-- **`lem:unit-inverse-walks`(i), (ii)** from the facts at the pairs: `Γ^U_□ = gamU 𝔔'_Γ R_W S_□ F'_□`. -/
theorem uip_i_ii {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (T.IsWide ΩD)] {RW : ℕ} (hRM : T.L ≤ T.R * T.L ^ T.mM)
    {𝔔 𝔔' : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} (h𝔔 : IsLocalDomains G 𝔔)
    (h𝔔' : IsLocalDomains G 𝔔') (hadm : ∀ Y Φ, Admissible hD RW 𝔔' Y Φ → Admissible hD RW 𝔔 Y Φ)
    {CU δU : ℝ} (hδU : 0 ≤ δU) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind T) (dataKind T) 𝔔 CU 0 δU ω b K) {KΓ : ℕ} (hKW : KΓ ≤ RW + 9) (n : ℕ)
    (Sq : Cube T hM hR → Set (LBond T)) (hSq0 : ∀ q c, c ∈ Sq q → cm c ∈ enl q 0)
    {γr γf θU CΓU : ℝ} (hγf : 0 < γf) (hθU : 0 ≤ θU) (hCΓ : CΓU = 8 * (2 * Real.sqrt N / γf))
    (hPF : ∀ q x Φ, (toDomainsDirichlet T hM hR hD).InD q → (Sq q).Nonempty → 0 ≤ x → x ≤ γr →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      UIPairFacts hG Sq (fun q Φ => ∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x γf θU q Φ)
    (F : Cube T hM hR → ℝ → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond T → Matrix (Fin N) (Fin N) ℂ))
    (hF : ∀ q x Φ, F q x Φ = FU (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)
    (hbar : Cube T hM hR → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ))
    (hhbar : ∀ q, hbar q = hMul (fun c => hWDir T hM hR hD q (cm c))) :
    ∃ ΓU : Cube T hM hR → ℝ → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond T → Matrix (Fin N) (Fin N) ℂ),
      (∀ q x Φ, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n → (Sq q).Nonempty → x ∈ Set.Icc 0 γr →
        Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
        ΓU q x Φ = (ΓU q x Φ).comp (restrBonds (Sq q)) ∧ ΓU q x Φ = (restrBonds (Sq q)).comp (ΓU q x Φ) ∧
        (∀ μ : LBond T → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → (∀ c, (ΓU q x Φ μ) c ∈ G.lieC) ∧
          F q x Φ (ΓU q x Φ μ) = restrBonds (Sq q) μ ∧ ΓU q x Φ (F q x Φ μ) = restrBonds (Sq q) μ) ∧
        (∀ μ : LBond T → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → (∀ c, c ∉ Sq q → μ c = 0) →
          3 / 4 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ Sq q),
            ntr ((μ c).conjTranspose * F q x Φ μ c)).re) ∧
        ∀ c c' Z, ‖entry (ΓU q x Φ) c c' Z‖ ≤ 2 * Real.sqrt N / γf * Real.exp (-(θU * T.dF (cm c) (cm c'))) * ‖Z‖) ∧
      let Dq := {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q ∧ (q.1 : ℕ) = n}
      ∀ ω₁ : Dq → RWalk hD RW, (∀ q, (ω₁ q).cubes = [(q.1, RW)]) →
        ∀ x ∈ Set.Icc (0 : ℝ) γr,
        (∃ b₁ : Dq → ℝ, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CΓU 0 θU ω₁ b₁
          (fun q Φ => (hbar q.1).comp ((ΓU q.1 x Φ).comp (hbar q.1)))) ∧
        (∃ b₂ : Dq → ℝ, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CΓU 0 θU ω₁ b₂
          (fun q Φ => (ΓU q.1 x Φ).comp (hbar q.1))) ∧
        ∀ (q : Dq) Φ, ContinuousOn (fun x => ΓU q.1 x Φ) (Set.Icc 0 γr) := by
  refine ⟨fun q x Φ => gamU (hD := hD) (RW := RW) 𝔔' RW Sq
    (fun q Φ => FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) q Φ,
    fun q x Φ hq hqn hne hx hΦ => ?_, ?_⟩
  · obtain ⟨-, -, p3, p4, p5, p6, p7⟩ := hPF q x Φ hq hne hx.1 hx.2 hΦ
    simp only [gamU, if_pos hΦ, hF]
    exact ⟨p3, p4, p5, p6, p7⟩
  intro Dq ω₁ hω₁ x hx
  have hCent0 : (0 : ℝ) ≤ 2 * Real.sqrt N / γf := by positivity
  have hpairII : ∀ q Φ, (toDomainsDirichlet T hM hR hD).InD q → (Sq q).Nonempty →
      Admissible hD RW 𝔔' (enl q (RW + 9)) Φ →
      (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x).comp
          (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)) = restrBonds (Sq q) ∧
        (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)).comp
          (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) = restrBonds (Sq q) ∧
        gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) =
          (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)).comp
            (restrBonds (Sq q)) ∧
        gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) =
          (restrBonds (Sq q)).comp
            (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x)) ∧
        ∀ c c' Z, ‖entry (gamOf (Sq q) (FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x))
          c c' Z‖ ≤ 2 * Real.sqrt N / γf * Real.exp (-(θU * T.dF (cm c) (cm c'))) * ‖Z‖ := by
    intro q Φ hq hne hΦ
    obtain ⟨p1, p2, p3, p4, -, -, p7⟩ := hPF q x Φ hq hne hx.1 hx.2 hΦ
    exact ⟨p1, p2, p3, p4, p7⟩
  have hbar1 : ∀ (q : Cube T hM hR) (c : LBond T), |hWDir T hM hR hD q (cm c)| ≤ 1 := fun q c => by
    have h := (toDomainsDirichlet T hM hR hD).pu_mem q (WalkBridge.lift T (cm c))
    have h' : 0 ≤ hWDir T hM hR hD q (cm c) ∧ hWDir T hM hR hD q (cm c) ≤ 1 := h
    rw [abs_of_nonneg h'.1]
    exact h'.2
  have hone : ∀ (q : Cube T hM hR) (c : LBond T), |(fun _ _ => (1 : ℝ)) q c| ≤ 1 := fun q c => by simp
  let ω₁D : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q} → RWalk hD RW := fun q =>
    if h : (q.1.1 : ℕ) = n then ω₁ ⟨q.1, q.2, h⟩ else walk1 hD RW q.1 q.2 RW le_rfl
  have hω₁D : ∀ q, (ω₁D q).cubes = [(q.1, RW)] := fun q => by
    simp only [ω₁D]
    split_ifs with h
    · exact hω₁ _
    · rfl
  let e : Dq ↪ {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q} :=
    ⟨fun q => ⟨q.1, q.2.1⟩, fun q q' h => Subtype.ext (Subtype.mk.inj h)⟩
  have hωe : (fun q => ω₁D (e q)) = ω₁ := funext fun q => by
    show (if h : (q.1.1 : ℕ) = n then ω₁ ⟨q.1, q.2.1, h⟩ else _) = ω₁ q
    rw [dif_pos q.2.2]
  have fam1 := (unit_inverse_ii (hD := hD) (RW := RW) hG hRM h𝔔 h𝔔' hadm hδU hK hKW Sq
    (fun q c _ => ⟨Set.mem_univ _, Set.mem_univ _⟩) hSq0 x hCent0 hθU hpairII
    (fun q c => hWDir T hM hR hD q (cm c)) (fun q c => hWDir T hM hR hD q (cm c)) hbar1 hbar1 ω₁D hω₁D).embed e
  have fam2 := (unit_inverse_ii (hD := hD) (RW := RW) hG hRM h𝔔 h𝔔' hadm hδU hK hKW Sq
    (fun q c _ => ⟨Set.mem_univ _, Set.mem_univ _⟩) hSq0 x hCent0 hθU hpairII
    (fun _ _ => (1 : ℝ)) (fun q c => hWDir T hM hR hD q (cm c)) hone hbar1 ω₁D hω₁D).embed e
  rw [hωe] at fam1 fam2
  simp only [hhbar]
  refine ⟨⟨_, fam1.congr_params hCΓ.symm rfl rfl⟩, ⟨fun _ => 8 * (2 * Real.sqrt N / γf), ?_⟩, fun q Φ => ?_⟩
  · have e2 : (fun (q : Dq) (Φ : Quad T N) => (hMul (fun _ => (1 : ℝ))).comp ((gamU (hD := hD) (RW := RW) 𝔔' RW Sq
        (fun q Φ => FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) (e q).1 Φ).comp
          (hMul (fun c => hWDir T hM hR hD (e q).1 (cm c))))) =
        fun q Φ => (gamU (hD := hD) (RW := RW) 𝔔' RW Sq
          (fun q Φ => FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x) (e q).1 Φ).comp
            (hMul (fun c => hWDir T hM hR hD (e q).1 (cm c))) := by
      funext q Φ
      rw [hMul_one, ContinuousLinearMap.id_comp]
    rw [e2] at fam2
    exact fam2.congr_params hCΓ.symm rfl rfl
  · beta_reduce
    by_cases hΦ : Admissible hD RW 𝔔' (enl q.1 (RW + 9)) Φ
    · have e3 : (fun y : ℝ => gamU (hD := hD) (RW := RW) 𝔔' RW Sq
          (fun q Φ => FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) y) q.1 Φ) =
          fun y => gamOf (Sq q.1) (FSqG hG (Sq q.1) (∑' ι : {ι | (ω ι).X ⊆ enl q.1 KΓ}, K ι.1 Φ) y) :=
        funext fun y => by simp only [gamU, if_pos hΦ]
      rw [e3]
      refine gamOf_continuousOn _ (fsq_continuous hG _ _) fun y hy => ?_
      obtain ⟨hFl, hFr⟩ := fsq_restr hG (Sq q.1) (∑' ι : {ι | (ω ι).X ⊆ enl q.1 KΓ}, K ι.1 Φ) y
      by_cases hne : (Sq q.1).Nonempty
      · obtain ⟨p1, p2, p3, p4, -⟩ := hPF q.1 y Φ q.2.1 hne hy.1 hy.2 hΦ
        exact (gamOf_eq _ _ _ hFl hFr p1 p2 p3.symm p4.symm).1
      · have h0 := restr_of_not_nonempty (N := N) hne
        have hF0 : FSqG hG (Sq q.1) (∑' ι : {ι | (ω ι).X ⊆ enl q.1 KΓ}, K ι.1 Φ) y = 0 := by
          rw [← hFl, h0, ContinuousLinearMap.zero_comp]
        rw [hF0, zero_add, compRestr, h0, sub_zero]
        exact ⟨1, rfl⟩
    · have e3 : (fun y : ℝ => gamU (hD := hD) (RW := RW) 𝔔' RW Sq
          (fun q Φ => FSqG hG (Sq q) (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) y) q.1 Φ) = fun _ => 0 :=
        funext fun y => by simp only [gamU, if_neg hΦ]
      rw [e3]
      exact continuousOn_const

end WalkFamilies
end CoreLean

end
