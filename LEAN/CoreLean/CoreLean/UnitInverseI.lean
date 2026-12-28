module

public import CoreLean.UnitInverseExt2

@[expose] public section

/-! # `lem:unit-inverse-walks`(i) at a pair of the statement

BALABAN_CORE.tex, l. 10757–10763, in the setting of `UnitInverseWalksStatementT`. At a pair admissible for `𝔔'_Γ` on
`□̃^{R_W+9}`, `□ ∈ 𝒟_n`:

* `adm_QGam_of_QGam'` makes it admissible for `𝔔_Γ`, and `𝔔'_Γ(□, R_W)` makes it small on `□̃^{R_W+9}` with
  `α + α₁ < c'_Γ`;
* `ext_at` gives `v` and `𝐁 ∈ 𝔤^c` with `e^{ia₀𝐁} = 𝐔^v` on `□̃^{K_Γ}` and the bounds `9c'_Γ`, `27c'_Γ`;
* `path_adm`: the pairs `(e^{ia₀t𝐁}, 0)`, `|t| < t₀`, are admissible for `𝔔_Γ` on `T^{(0)}` if `36t₀c'_Γ` lies below
  `c_cube`, `c_E`, `c_Γ`; `walkConfig_zero`: `(1, 0)` is as in `thm:walks`;
* `ref_facts` at `(1, 0)`, `unit_inverse_at`, and `gamOf_eq`: `Γ^U_□ = gamOf S_□ F'_□` (`unit_inverse_pair`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing MultiscaleAverages RetainedGauge
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
/-- The membership of `𝔔_Γ(□, r)` depends on the configuration only. -/
lemma qGam_U {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (ccube cE : ℝ) (RX : ℕ) (cGam : ℝ)
    (q : Cube S hM hR) (r : ℕ) (Φ Φ' : Quad S N) (h : Φ.U = Φ'.U) :
    Φ ∈ QGam (hM := hM) (hR := hR) G ccube cE RX cGam q r ↔ Φ' ∈ QGam (hM := hM) (hR := hR) G ccube cE RX cGam q r := by
  unfold QGam QY QSmall
  split_ifs <;> simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ, h]

include hG in
/-- **The path `t ↦ (e^{ia₀t𝐁}, 0)` is admissible** for `𝔔_Γ` on `T^{(0)}` for `|t| < t₀`. -/
lemma path_adm {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {n : ℕ}
    (hidx : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q → (q.1 : ℕ) ≤ n)
    {B : Form1 N (SequenceAverages.N0 S)} (hB : ∀ μ x, B μ x ∈ G.lieC) {c : ℝ} (hc : 0 < c)
    (hv1 : ∀ μ x, (S.L : ℝ) ^ n * ‖B μ x‖ ≤ 9 * c)
    (hv2 : ∀ ν μ x, ((S.L : ℝ) ^ n) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ 27 * c)
    {ccube cE cGam t₀ : ℝ} (RX : ℕ) (hthr : t₀ * (36 * c) ≤ min ccube (min cE cGam)) (t : ℂ) (ht : ‖t‖ < t₀) :
    Admissible hD RW (QGam (hM := hM) (hR := hR) G ccube cE RX cGam) Set.univ
      (Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) (t • B)) 0) := by
  obtain ⟨h1, h2⟩ := bounds_smul hv1 hv2 t
  have hlt : ‖t‖ * (9 * c) + ‖t‖ * (27 * c) < min ccube (min cE cGam) := by
    have : ‖t‖ * (36 * c) < t₀ * (36 * c) := mul_lt_mul_of_pos_right ht (by positivity)
    linarith
  have htB : ∀ μ x, (t • B) μ x ∈ G.lieC := fun μ x =>
    (GaugeGroup.mem_lieCSubmodule hG).1 ((GaugeGroup.lieCSubmodule hG).smul_mem t
      ((GaugeGroup.mem_lieCSubmodule hG).2 (hB μ x)))
  exact adm_QGam_of_bounds hD RW G hidx htB (by positivity) (by positivity) h1 h2 RX
    (lt_of_lt_of_le hlt (min_le_left _ _)) (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _)))
    (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _)))

include hG in
/-- **`(1, 0)`, written `(e^{ia₀·0·𝐁}, 0)`, is as in `thm:walks`** on a sequence without domains of the index `n + 2`. -/
lemma walkConfig_zero {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {n : ℕ} (hΩ : ∀ x, S.ef x ∉ S.Ω (n + 2)) {B : Form1 N (SequenceAverages.N0 S)}
    (hB : ∀ μ x, B μ x ∈ G.lieC) {aw : ℝ} (haw : 0 < aw) :
    WalkConfig G S ΩD aw (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) ((0 : ℂ) • B)) := by
  have h0 : ∀ μ x, ((0 : ℂ) • B) μ x ∈ G.lieC := fun μ x => by
    rw [zero_smul]
    exact (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  refine walkConfig_of_bounds G hΩ h0 le_rfl le_rfl (fun μ x => ?_) (fun ν μ x => ?_) (by simpa using haw.le)
  · simp
  · simp

/-- **`lem:unit-inverse-walks`(i) at a pair of the statement**: `Γ^U_□ = gamOf S_□ F'_□` inverts `F^U_□` on the
`𝔤^c`-valued functions on `S_□`, with the positivity `¾γ_f` and the entries `√N(2/γ_f)e^{-θd}`. -/
theorem unit_inverse_pair (hGc : IsClosed G.mats) (hcomp : G.carrier ≤ G.complexified) (S : SeqDom) (n : ℕ)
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
      (enl q (RW + 9)) Φ) :
    let Sq : Set (LBond (walkSeq S n mw hmw hC)) := {c | c ∈ sBondSet S n Sb ∧ cm c ∈ enl q 0}
    let F := FSqG hG Sq (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x
    let θ := min (δU / 4) (min (δU / 2)
      (γf * δU / (6 * ((x + Real.sqrt N * (countND RW * CU)) + (x + 1)) *
        (4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (δU / 2)))))
    F.comp (gamOf Sq F) = restrBonds Sq ∧ (gamOf Sq F).comp F = restrBonds Sq ∧
      gamOf Sq F = (gamOf Sq F).comp (restrBonds Sq) ∧ gamOf Sq F = (restrBonds Sq).comp (gamOf Sq F) ∧
      (∀ μ : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) →
        (∀ c, gamOf Sq F μ c ∈ G.lieC) ∧
        FU Sq (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x (gamOf Sq F μ) = restrBonds Sq μ ∧
        gamOf Sq F (FU Sq (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x μ) = restrBonds Sq μ) ∧
      (∀ μ : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) →
        (∀ c, c ∉ Sq → μ c = 0) →
        3 / 4 * γf * ∑ c, hs2 (μ c) ≤ (∑ c ∈ Finset.univ.filter (· ∈ Sq),
          ntr ((μ c).conjTranspose * FU Sq (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x μ c)).re) ∧
      ∀ c c' Z, ‖entry (gamOf Sq F) c c' Z‖ ≤
        Real.sqrt N * (2 / γf * Real.exp (-(θ * (walkSeq S n mw hmw hC).dF (cm c) (cm c')))) * ‖Z‖ := by
  intro Sq F θ
  -- admissibility for `𝔔_Γ` and smallness on `□̃^{R_W+9}`
  have hadmΓ := adm_QGam_of_QGam' (hD := hD) hRW0 hRWX hΦ
  have hsmall : Φ ∈ QSmall G cGam' (RW + 9) q := by
    have h := hΦ q RW hq le_rfl subset_rfl
    unfold QGam' at h
    rwa [if_pos ⟨rfl, hqn⟩] at h
  -- the extension
  obtain ⟨v, B', hv, hB'c, hBag, hv1, hv2⟩ := ext_at hG q hKW hc32 Φ hsmall
  rw [hqn] at hv1 hv2
  have hidx := index_le_of_InD S mw hmw hC hD
  have hpath := path_adm hG hD RW hidx hB'c hcG' hv1 hv2 RX hthr
  have hΩ : ∀ y, (walkSeq S n mw hmw hC).ef y ∉ (walkSeq S n mw hmw hC).Ω (n + 2) := by
    intro y hy
    have e : (walkSeq S n mw hmw hC).Ω (n + 2) = ∅ := by
      show (if n + 2 ≤ n then S.Ω (n + 2) else ∅) = ∅
      rw [if_neg (by omega)]
    rw [e] at hy
    exact hy
  have hwc0 := walkConfig_zero (ΩD := ΩD) hG hΩ hB'c haw
  have hadm0 := hpath 0 (by rw [norm_zero]; linarith)
  -- the reference facts at `(1, 0)`
  obtain ⟨hlie0, hpos0⟩ := ref_facts hG hGc S n hn hmw hC hδU.le hK Sb hSb hexpU B' hadm0 hwc0 hTL hh hm hLog
    hrM hrMG hlow
  have hΦ₁ : Admissible hD RW (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) Set.univ
      (Quad.ofPair (AverageHolo.moveC 1 B') 0) := by
    have h := hpath 1 (by rw [norm_one]; exact ht₀)
    rwa [one_smul] at h
  have hlong' : ∀ ι, ¬ (ω ι).X ⊆ enl q KΓ → ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z,
      ‖entry (K ι (Quad.ofPair (AverageHolo.moveC 1 B') 0)) c c' Z‖ ≤
        b ι * Real.exp (-(11 * δU * ((walkSeq S n mw hmw hC).L : ℝ) ^ (walkSeq S n mw hmw hC).mM)) *
          Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ :=
    fun ι hι c hc c' hc' Z => hlong ι hι _ (hΦ₁.mono (Set.subset_univ _)) c hc c' hc' Z
  have hSbsn : ∀ c ∈ sBondSet S n Sb, c.1.1 = n := fun c hc => by
    obtain ⟨b, -, hb⟩ := hc
    rw [← hb]
  have hΦY : Admissible hD RW (QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam) (enl q KΓ) Φ :=
    hadmΓ.mono (enl_mono q (by omega))
  -- the inverse at the given pair
  obtain ⟨Γ, hFΓ, hΓF, hΓR, hRΓ, hlie, hpos, hent⟩ := unit_inverse_at hG hsep
    (fun q' r Φ₁ Φ₂ h => qGam_U ccube cE RX cGam q' r Φ₁ Φ₂ h) h𝔔loc.1 hCU hδU hK hindep hπK (sBondSet S n Sb) n
    hSbsn q (enl q KΓ) B' hB'c ht₀ hpath hγf hγf1 hx hlie0 hpos0 hlong' hsmT hsmE hr1 hr2 Φ hΦY v hv
    (fun y => hcomp (hv y)) hBag
  -- `gamOf` is this inverse
  have hFl : (restrBonds Sq).comp F = F := by
    simp only [F, FSqG]
    conv_lhs => rw [← ContinuousLinearMap.comp_assoc, restr_idem]
  have hFr : F.comp (restrBonds Sq) = F := by
    simp only [F, FSqG]
    conv_lhs => rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restr_idem]
  have hg := (gamOf_eq Sq F Γ hFl hFr hFΓ hΓF hΓR.symm hRΓ.symm).2
  rw [hg]
  exact ⟨hFΓ, hΓF, hΓR, hRΓ, hlie, hpos, hent⟩

end WalkFamilies
end CoreLean

end
