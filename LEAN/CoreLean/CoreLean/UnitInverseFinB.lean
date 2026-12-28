module

public import CoreLean.UnitInverseFinA

@[expose] public section

/-! # `lem:unit-inverse-walks`(iv)

BALABAN_CORE.tex, l. 10768, on the torus. From the facts of (i) at the pairs (`UIPairFacts`), the conditions on `M`,
and the smallness of `θ^U_Θ`: `unit_inverse_par_walks` (the family of `lem:parametrix-walks` for `𝒜 = 𝒦π ⊕ 𝒵^U`, with
`S'_□ ∩ S = S_□`, the long terms of the statement on `S_□`, and `q.1 = n` for the cubes meeting `S`), `restrict_family`
(the family `1_S(⋯)1_S`, which expands the inverse of `x1_S + Γ_S` on the `𝔤^c`-valued functions), and the test of Schur
`gammaS_norm_le` with the row sums `4c₁(½, 2δ_U)` over `S` (`sbond_row`), `‖Γ_S‖ ≤ N_𝒟C_U·4c₁(½, 2δ_U) ≤ γ_r - 1`
(`uip_iv`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing MultiscaleAverages RetainedGauge
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- `N_𝒟C_U·4c ≤ γ_r - 1` for `4√NN_𝒟C_Uc + 1 ≤ γ_r`. -/
lemma aux_schur (ND CU c s γr : ℝ) (hND : 0 ≤ ND) (hCU : 0 ≤ CU) (hc : 0 ≤ c) (hs : 1 ≤ s)
    (h : 4 * s * ND * CU * c + 1 ≤ γr) : ND * CU * (4 * c) ≤ γr - 1 := by
  have : ND * CU * c ≤ s * (ND * CU * c) := le_mul_of_one_le_left (by positivity) hs
  nlinarith

/-- **`lem:unit-inverse-walks`(iv)** from the facts at the pairs, the conditions on `M`, and the smallness of
`θ^U_Θ`. -/
theorem uip_iv (S : SeqDom) (n : ℕ) (hn : n < S.k) {mw : ℕ} (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX KΓ : ℕ} (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX)
    (hsep : 27 * ((20 + 2 * RW) * (walkSeq S n mw hmw hC).L) ≤ (walkSeq S n mw hmw hC).R)
    (h32 : 32 * (walkSeq S n mw hmw hC).L ≤ KΓ) (hKW : KΓ ≤ RW + 9) (hR4 : 4 ≤ S.R)
    {ccube cE cGam cGam' : ℝ} (hc256 : cGam' ≤ 1 / 256)
    {CU δU aw : ℝ} (hCU : 0 ≤ CU) (hδU : 0 < δU) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
        (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)}
    (h𝔔 : IsLocalDomains G (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam))
    (hK : IsWalkFamily G (dataKind _) (dataKind _) (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam)
      CU 0 δU ω b K)
    (hπK : ∀ ι Φ, (projD hG (walkSeq S n mw hmw hC)).comp (K ι Φ) = K ι Φ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    (hRK : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ)
    {rM : ℝ} (goodσ : Quad (walkSeq S n mw hmw hC) N → CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n → Prop)
    (hexpU : ∀ Φ, Admissible hD RW (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) Set.univ Φ →
      WalkConfig G (walkSeq S n mw hmw hC) ΩD aw Φ.U → (∃ σ, goodσ Φ σ) ∧
      ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U 0 σ Sb))
    (hlongK : ∀ q : Cube (walkSeq S n mw hmw hC) hM hR, (toDomainsDirichlet _ hM hR hD).InD q → (q.1 : ℕ) = n →
      {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0}.Nonempty → ∀ ι,
      ¬ (ω ι).X ⊆ enl q KΓ → ∀ Φ, Admissible hD RW (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam)
        (ω ι).X Φ →
      ∀ c ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0},
      ∀ c' ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0}, ∀ Z,
        ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * ((walkSeq S n mw hmw hC).L : ℝ) ^
          (walkSeq S n mw hmw hC).mM)) * Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    {γr γf θU : ℝ} (hγf : 0 < γf) (hθU0 : 0 < θU) (hθU4 : θU ≤ δU / 4) (hθ1 : θU ≤ 1)
    (hCent1 : 1 ≤ 2 * Real.sqrt N / γf)
    (hPF : ∀ q x Φ, (toDomainsDirichlet _ hM hR hD).InD q →
      {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0}.Nonempty → 0 ≤ x → x ≤ γr →
      Admissible hD RW (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam') (enl q (RW + 9)) Φ →
      UIPairFacts hG (fun q => {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0})
        (fun q Φ => ∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x γf θU q Φ)
    (hMc : ∀ k : ℕ, k ≤ 3 → ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 4) (θU / 2 ^ k) ≤
        (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ) ∧
      ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 2) (θU / 2 ^ k) ≤
        (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ) ∧
      4 * |((0 : ℤ) : ℝ)| * Real.log (walkSeq S n mw hmw hC).L ≤
        θU / 2 ^ k * (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hsm : ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (θU / 4) * countN2 (walkSeq S n mw hmw hC).L RW *
      (8 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 4) θU * ((walkSeq S n mw hmw hC).L : ℝ) ^ (0 : ℤ).natAbs *
        countN2 (walkSeq S n mw hmw hC).L RW * (8 * (2 * Real.sqrt N / γf)) *
        (1 * Real.sqrt N * CU + (1 + Real.sqrt N)) *
        (Cpu (walkSeq S n mw hmw hC).L * ((walkSeq S n mw hmw hC).L : ℝ) ^ 2) * (walkSeq S n mw hmw hC).L *
        ((δU * ((walkSeq S n mw hmw hC).L : ℝ) ^ (walkSeq S n mw hmw hC).mM)⁻¹ +
          Real.exp (-(11 * δU * ((walkSeq S n mw hmw hC).L : ℝ) ^ (walkSeq S n mw hmw hC).mM)))) ≤ 1 / 2)
    (hr3 : ((walkSeq S n mw hmw hC).toContSeq).r1 (1 / 2) (2 * δU) ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hγr : 4 * Real.sqrt N * countND RW * CU * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (2 * δU) + 1 ≤ γr)
    {CinvU : ℝ} (hCinv : CinvU = 8 * (2 * Real.sqrt N / γf) *
      (1 + ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 4) (θU / 4))) :
    let ω' := uipW hD ω KΓ
    let K' := uipKR hG hD (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam') K ω KΓ
      {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb}
    ∃ b' : uipIdx hD ω KΓ → ℝ,
      (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC))
        (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam') CinvU 0 (θU / 8) ω' b' (K' x)) ∧
      (∀ j Φ, ContinuousOn (fun x => K' x j Φ) (Set.Icc 0 γr)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K' x j Φ)) ∧
      ∀ Φ, Admissible hD RW (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam') Set.univ Φ →
        WalkConfig G (walkSeq S n mw hmw hC) ΩD aw Φ.U → ∀ σ, goodσ Φ σ →
        ‖GammaS hG S n ΩD Φ.U 0 σ Sb‖ ≤ γr - 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ),
          Inv = (restrS S n Sb).comp (Inv.comp (restrS S n Sb)) ∧
          (∀ μ : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) →
            (∀ c, Inv μ c ∈ G.lieC) ∧
            ((x : ℂ) • restrS S n Sb + GammaS hG S n ΩD Φ.U 0 σ Sb :
              (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
                (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)) (Inv μ) = restrS S n Sb μ ∧
            Inv (((x : ℂ) • restrS S n Sb + GammaS hG S n ΩD Φ.U 0 σ Sb :
              (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
                (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)) μ) = restrS S n Sb μ) ∧
          IsWalkExpansion (K' x) Φ Inv := by
  intro ωP KP
  have hRM1 : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^
      (walkSeq S n mw hmw hC).mM := L_le_RM hR
  have hRS : restrS (N := N) S n Sb = restrBonds {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb} :=
    restrS_eq S n Sb
  have h𝔔' := qGam'_localDomains (n := n) hG hc256 RX RW h𝔔
  have hKS : ∀ ι Φ, (restrBonds ({c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb})).comp (K ι Φ) = K ι Φ ∧
      (K ι Φ).comp (restrBonds ({c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb})) = K ι Φ := by
    intro ι Φ
    have h := hRK ι Φ
    rw [hRS] at h
    exact h
  -- the bonds of `S` are retained
  have hSR : {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb} ⊆
      BlockFormDirichlet.retainedLayerBonds (walkSeq S n mw hmw hC) ΩD := fun c hc => by
    obtain ⟨b, hb, hbc⟩ := hc
    exact retained_of_fromBO hn (stepIn_walk hmw hC hn hR) ⟨b, (hSb hb).1, hbc⟩
  -- the long terms of the statement, on `S_□` (the cubes meeting `S` have the index `n`)
  have hlongK' : ∀ q, (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD q → ∀ ι, ¬ (ω ι).X ⊆ enl q KΓ →
      ∀ Φ, Admissible hD RW (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) (ω ι).X Φ → ∀ c c',
      cm c ∈ enl q 0 → cm c' ∈ enl q 0 → c ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb} →
      c' ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb} → ∀ Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * ((walkSeq S n mw hmw hC).L : ℝ) ^
        (walkSeq S n mw hmw hC).mM)) * Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := by
    intro q hq ι hι Φ hΦ c c' hc hc' hcS hc'S Z
    exact hlongK q hq (sbond_index S hn mw hmw hC hD hR4 hSb q hq c hcS hc) ⟨c, hcS, hc⟩ ι hι Φ hΦ c ⟨hcS, hc⟩ c'
      ⟨hc'S, hc'⟩ Z
  -- the local inverses of (i) on `S'_□ ∩ S = S_□`
  have hpairIV : ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ q Φ, (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD q →
      {c | c ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb} ∧ c ∈ SsqU hD q}.Nonempty →
      Admissible hD RW (QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam') (enl q (RW + 9)) Φ →
      let Sq := {c | c ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb} ∧ c ∈ SsqU hD q}
      let F' := FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x
      F'.comp (gamOf Sq F') = restrBonds Sq ∧ (gamOf Sq F').comp F' = restrBonds Sq ∧
        gamOf Sq F' = (gamOf Sq F').comp (restrBonds Sq) ∧ gamOf Sq F' = (restrBonds Sq).comp (gamOf Sq F') ∧
        ∀ c c' Z, ‖entry (gamOf Sq F') c c' Z‖ ≤
          2 * Real.sqrt N / γf * Real.exp (-(θU * (walkSeq S n mw hmw hC).dF (cm c) (cm c'))) * ‖Z‖ := by
    intro x hx q Φ hq hne hΦ
    have hSeq : {c | c ∈ {c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb} ∧ c ∈ SsqU hD q} =
        {c | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0} :=
      Set.ext fun c => ⟨fun h => ⟨h.1, (SsqU_mem hD q c h.2).2⟩, fun h => ⟨h.1, mem_SsqU hD hq (hSR h.1) h.2⟩⟩
    rw [hSeq] at hne
    obtain ⟨p1, p2, p3, p4, -, -, p7⟩ := hPF q x Φ hq hne hx.1 hx.2 hΦ
    simp only [hSeq]
    exact ⟨p1, p2, p3, p4, p7⟩
  -- `lem:parametrix-walks` for `𝒜` and the family on `S`
  obtain ⟨b', hfam, hcont, hpres, hinv⟩ := unit_inverse_par_walks hG hD hsep h𝔔 h𝔔'
    (fun q r => qGam'_sub hRW0 hRWX q r) hδU hK ({c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb}) hKS h32
    hKW (Real.exp_pos (-(11 * δU * ((walkSeq S n mw hmw hC).L : ℝ) ^ (walkSeq S n mw hmw hC).mM))).le hlongK'
    (Set.Icc 0 γr) (fun x hx => hx.1) hCent1 hθU0 (by linarith) hθ1 hpairIV hMc hsm
  obtain ⟨r1, r2, r3⟩ := restrict_family hG hD (X := Set.Icc 0 γr) (fun x hx => hx.1)
    ({c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb}) hSR hKS hπK hfam hcont hinv
  refine ⟨b',
    fun x hx => (r1 x hx).congr_params hCinv.symm rfl rfl, r2,
    fun x hx j Φ => presLie_comp (presLie_restr hG _) (presLie_comp
      (hpres (fun ι Φ' => presLie_of_projD hG (hπK ι Φ')) x hx j Φ) (presLie_restr hG _)),
    fun Φ hΦ hWC σ hσ => ⟨?_, fun x hx => ?_⟩⟩
  · -- the test of Schur
    have hΦ𝔔 := adm_QGam_of_QGam' hRW0 hRWX hΦ
    have hexp := (hexpU Φ hΦ𝔔 hWC).2 σ hσ
    obtain ⟨hΓl, hΓr, -⟩ := expansion_props hG ({c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb}) hKS hπK
      hexp
    have hc2 := c1_pos (walkSeq S n mw hmw hC) (α := 1 / 2) (δ := 2 * δU) (by norm_num) (by positivity)
    have hn' := gammaS_norm_le hsep hCU hδU.le hK Φ hΦ𝔔 _ hexp
      ({c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb}) hΓl hΓr
      (Crow := 4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (2 * δU)) (by positivity)
      (fun c hc => sbond_row S n (walkSeq S n mw hmw hC) rfl hRM1
        ({c : LBond (walkSeq S n mw hmw hC) | c ∈ sBondSet S n Sb})
        (fun c hc => by obtain ⟨b, -, hbc⟩ := hc; rw [← hbc]) hδU hr3 c hc)
    have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
    have hsqN : (1 : ℝ) ≤ Real.sqrt N := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
    exact hn'.trans (aux_schur _ _ _ _ _ hND hCU hc2.le hsqN hγr)
  · -- the inverse on the `𝔤^c`-valued functions on `S`
    rw [hRS]
    exact r3 Φ hΦ _ ((hexpU Φ (adm_QGam_of_QGam' hRW0 hRWX hΦ) hWC).2 σ hσ) x hx

end WalkFamilies
end CoreLean

end
