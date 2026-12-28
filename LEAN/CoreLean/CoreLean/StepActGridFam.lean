module

public import CoreLean.GridUIP
public import CoreLean.GridReal
public import CoreLean.GridSupp
public import CoreLean.StepActOps
public import CoreLean.WalkLocalityFams

@[expose] public section

/-! # The families of the activities under a grid map

BALABAN_CORE.tex, `prop:activity-locality` (proof), with `lem:walk-locality`: on a bundled setting of two walk sequences
the families of `Γ_S(𝐔, 𝐉)` and of `Γ_S(𝐔, 𝐉)^{-1/2}` of a step, and their real versions, are carried by the grid map, for
sets `S`, `S'` of bonds which correspond at the bonds with their first end in the domain of the map.
* `lfK_continuousOn` : the terms of `lem:logarithm-walks` at `1_S + sΓ` are continuous in `s`;
* `WGrid.famTransport_stΓ`, `WGrid.famTransport_stT`, `WGrid.famTransport_stL` : the three transports;
* `WGrid.famTransport_stΓ_real`, `WGrid.famTransport_stT_real` : the real versions. -/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity

section Cont

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "E" => (LBond S → Matrix (Fin N) (Fin N) ℂ)

/-- **The terms of the family of `(1_S + s(Γ⁰ + Γ^J))^{-1}` are continuous in `s`**: they are finite products of
operators which are constant or linear in `s`. -/
theorem lfK_continuousOn (Sset : Set (LBond S)) {I I' : Type} (ω : I → RWalk hD RW) (Γf : I → Quad S N → E →L[ℂ] E)
    (ω' : I' → RWalk hD RW) (Γ'f : I' → Quad S N → E →L[ℂ] E) (X : Set ℝ) (j : lfIdx hD ω ω') (Φ : Quad S N) :
    ContinuousOn (fun s => lfK hD Sset ω Γf ω' Γ'f s j Φ) X := by
  have h0 : ∀ i, ContinuousOn (fun s => lfFN hD Sset ω Γf s i Φ) X := by
    rintro (q | l)
    · exact continuousOn_const
    · exact continuousOn_foldr (fun ι s => (-(s : ℂ)) • Γf ι Φ)
        (fun ι => ((Complex.continuous_ofReal.neg).smul continuous_const).continuousOn) l.1
  rcases j with i | p
  · exact h0 i
  · exact (h0 p.1.1).clm_comp (continuousOn_foldr
      (fun (q : ProdIdx ω' (lfN hD ω)) s => (-((s : ℂ) • Γ'f q.1.1 Φ)).comp (lfFN hD Sset ω Γf s q.1.2 Φ))
      (fun q => ((Complex.continuous_ofReal.smul continuous_const).neg.continuousOn).clm_comp (h0 q.1.2)) p.1.2.1)

end Cont

end WalkFamilies

namespace GridMaps
namespace WGrid

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] (W : WGrid) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The sets `S`, `S'` of bonds of `T^{(n)}` correspond on the domain of the map.** -/
def SbCorr (Sb : Set (Fin 4 × Site (nn (hS W.S) W.S.mT W.S.k W.n)))
    (Sb' : Set (Fin 4 × Site (nn (hS W.S') W.S'.mT W.S'.k W.n))) : Prop :=
  ∀ (c : LBond W.T) (hc : initialFine W.T c ∈ W.X), c ∈ sBondSet W.S W.n Sb ↔ W.lbMap c hc ∈ sBondSet W.S' W.n Sb'

variable {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW)
  {ccube cE cGam cGam' cGam'U γ β aw rM γr γbF γbU CU δU CD CD' δI CinvU γf : ℝ}
  {Sb : Set (Fin 4 × Site (nn (hS W.S) W.S.mT W.S.k W.n))}
  {Sb' : Set (Fin 4 × Site (nn (hS W.S') W.S'.mT W.S'.k W.n))}
  (P : UnitPieces (hmw := W.hmw) (hC := W.hC) (hM := W.hM) (hR := W.hR) hG W.hD W.hme W.heM RW RX hRW hRXW ccube cE cGam cGam'
    cGam'U γ β aw rM γr γbF γbU CU δU CD δI CinvU γf Sb)
  (P' : UnitPieces (hmw := W.hmw') (hC := W.hC') (hM := W.hM') (hR := W.hR') hG W.hD' W.hme W.heM' RW RX hRW hRXW ccube cE
    cGam cGam' cGam'U γ β aw rM γr γbF γbU CU δU CD' δI CinvU γf Sb')
  (hSb : W.SbCorr Sb Sb') (hO : W.InRegion) (hB : W.Built)
  (hΩ : W.S.Ω (W.n + 2) = ∅) (hΩ' : W.S'.Ω (W.n + 2) = ∅) (hL5 : 5 ≤ W.S.L) (hRX : 32 * W.T.L ≤ RX) (hRWX : RW ≠ RX)
  (hγ : 0 < γ) (hδU : 0 ≤ δU) (hsz : (20 + 2 * RW) * W.S.L * W.S.L ^ W.mw ≤ W.S.L ^ W.S.mM)
  (hT : 10 * W.S.L ^ W.S.mM < W.S.L ^ W.S.mT) (hsz' : (20 + 2 * RW) * W.S'.L * W.S'.L ^ W.mw ≤ W.S'.L ^ W.S'.mM)
  (hT' : 10 * W.S'.L ^ W.S'.mM < W.S'.L ^ W.S'.mT)

local notation "QX" => QGamXT (hM := W.hM) (hR := W.hR) (N := N) G ccube cE RX cGam RW W.n cGam' γ β
local notation "QU" => QGam' (hM := W.hM) (hR := W.hR) (N := N) G ccube cE RX cGam RW W.n cGam'U
local notation "QU'" => QGam' (hM := W.hM') (hR := W.hR') (N := N) G ccube cE RX cGam RW W.n cGam'U

include P P' hSb hO hB hΩ hΩ' hL5 hRX hRWX hγ hδU hsz hT hsz' hT'

/-- **The families of `Γ_S(𝐔, 0)` and of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` are carried**, the first on the larger domains
`𝔔'_Γ(c'_{Γ,U})` on which the family of its inverse is formed. -/
theorem famTransport_stFD :
    FamTransport W.τ W.hk W.transportD W.transportD QU (fun ω => ω.X) (fun ω => ω.X)
      (stωF W.hD RW RX hRW hRXW) (stKF hG W.hD W.hme W.heM RW RX hRW hRXW γbF Sb)
      (stωF W.hD' RW RX hRW hRXW) (stKF hG W.hD' W.hme W.heM' RW RX hRW hRXW γbF Sb') ∧
    FamTransport W.τ W.hk W.transportD W.transportD QX (fun ω => ω.X) (fun ω => ω.X)
      (stFU hG W.hD W.hme W.heM RW RX hRW hRXW γbU Sb).ω (stFU hG W.hD W.hme W.heM RW RX hRW hRXW γbU Sb).K
      (stFU hG W.hD' W.hme W.heM' RW RX hRW hRXW γbU Sb').ω (stFU hG W.hD' W.hme W.heM' RW RX hRW hRXW γbU Sb').K := by
  obtain ⟨BY, δY, b, hδY, hY⟩ := P.famY
  obtain ⟨BY', δY', b', hδY', hY'⟩ := P'.famY
  have hRW0 : RW ≠ 0 := by omega
  have h1 : ∀ T : SeqDom, 12 * T.L ≤ T.R → T.L ≤ T.R * T.L ^ T.mM := fun T h =>
    (show T.L ≤ T.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hsm := W.hsm_of hsz hT
  have hsm' := W.hsm_of' hsz' hT'
  have hρd := hρd_of W hB.1 hB.2
  have hL2 : 2 ≤ hS W.T := W.hL5_of hL5
  have hbO := W.hbO_of_region hO
  have hBIW : W.BIWConv hG hRW γbU RX ccube cE := by
    have h :=
      W.isq_pair hG γbU hsm hsm' (by omega) (fun q r => qY_sub_qu (ccube := ccube) (cE := cE) (RX := RX) q r)
        (fun q r => qY_sub_qu (ccube := ccube) (cE := cE) (RX := RX) q r)
        (QY_corr (hM := W.hM) (hR := W.hR) (hM' := W.hM') (hR' := W.hR') W.hL G ccube cE RX)
        (h1 _ W.hR) (h1 _ W.hR') hδY hδY' hY hY'
    unfold WGrid.BIWConv
    convert h using 2
  have hUY : ∀ q r, QU q r ⊆ QY (hM := W.hM) (hR := W.hR) (N := N) G ccube cE RX q r := fun q r Φ h =>
    qGam_sub_QY G ccube cE RX cGam q r (qGam'_sub_qGam G hRW0 hRWX q r h)
  have hUY' : ∀ q r, QU' q r ⊆ QY (hM := W.hM') (hR := W.hR') (N := N) G ccube cE RX q r := fun q r Φ h =>
    qGam_sub_QY G ccube cE RX cGam q r (qGam'_sub_qGam G hRW0 hRWX q r h)
  have hSb1 : ∀ (c : LBond W.T) (hc : initialFine W.T c ∈ W.X), _ := fun c hc => hSb c hc
  have hYB := (W.famTransport_mwYB hG hRW hρd (QY_reset ccube cE RX)).mono_dom hUY
  constructor
  · exact W.famTransport_ufwKc hG hRXW γbF hL2 hΩ hΩ' hSb1 hbO hsz hT hsz' hT' hRX
      (fun q r => (hUY q r).trans fun _ h => qY_sub_qu q r h) (fun q r => (hUY' q r).trans fun _ h => qY_sub_qu q r h)
      (QGam'_corr (hM := W.hM) (hR := W.hR) (hM' := W.hM') (hR' := W.hR') W.hL G ccube cE RX cGam RW W.n cGam'U)
      (h1 _ W.hR) (h1 _ W.hR') hδY hδY' hY hY'
      (by convert hYB using 2)
  · exact W.famTransport_uKf hG hRW hRXW γbU hL2 hRW0 hRWX hγ hρd hsm hsm' hRX hBIW (W.tKTm_supp hG hRW hRXW γbU)
      (W.uKTT_supp hG hRW hRXW γbU) hbO hSb1

/-- **`eq:walk-locality` for the family of `Γ_S(𝐔, 𝐉)`** of a step. -/
theorem famTransport_stΓ :
    FamTransport W.τ W.hk W.transportD W.transportD QX (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim (stωF W.hD RW RX hRW hRXW) (stFU hG W.hD W.hme W.heM RW RX hRW hRXW γbU Sb).ω)
      (Sum.elim (stKF hG W.hD W.hme W.heM RW RX hRW hRXW γbF Sb) (stFU hG W.hD W.hme W.heM RW RX hRW hRXW γbU Sb).K)
      (Sum.elim (stωF W.hD' RW RX hRW hRXW) (stFU hG W.hD' W.hme W.heM' RW RX hRW hRXW γbU Sb').ω)
      (Sum.elim (stKF hG W.hD' W.hme W.heM' RW RX hRW hRXW γbF Sb')
        (stFU hG W.hD' W.hme W.heM' RW RX hRW hRXW γbU Sb').K) := by
  obtain ⟨hF, hD⟩ := W.famTransport_stFD hG hRW hRXW P P' hSb hO hB hΩ hΩ' hL5 hRX hRWX hγ hδU hsz hT hsz' hT'
  exact (hF.mono_dom fun q r _ h => qGam'_mono G le_rfl le_rfl P.cG'_le q r (qGamXT_sub_qGam' q r h)).sumElim hD

/-- **`eq:walk-locality` for the family of `Γ_S(𝐔, 𝐉)^{-1/2}`** of a step (`lem:square-root-walks`), `γ_r > 0`. -/
theorem famTransport_stT (hγr : 0 < γr) :
    FamTransport W.τ W.hk W.transportD W.transportD QX (fun ω => ω.X) (fun ω => ω.X)
      (stωT hG W.hD W.hme W.heM RW RX hRW hRXW γbU Sb)
      (stKT hG W.hD W.hme W.heM RW RX hRW hRXW ccube cE cGam cGam'U γbF γbU γr Sb)
      (stωT hG W.hD' W.hme W.heM' RW RX hRW hRXW γbU Sb')
      (stKT hG W.hD' W.hme W.heM' RW RX hRW hRXW ccube cE cGam cGam'U γbF γbU γr Sb') := by
  obtain ⟨hF, hD⟩ := W.famTransport_stFD hG hRW hRXW P P' hSb hO hB hΩ hΩ' hL5 hRX hRWX hγ hδU hsz hT hsz' hT'
  have hRW0 : RW ≠ 0 := by omega
  have h1 : ∀ T : SeqDom, 12 * T.L ≤ T.R → T.L ≤ T.R * T.L ^ T.mM := fun T h =>
    (show T.L ≤ T.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hsm := W.hsm_of hsz hT
  have hsm' := W.hsm_of' hsz' hT'
  have hsub : ∀ q r, QX q r ⊆ QU q r := fun q r _ h =>
    qGam'_mono G le_rfl le_rfl P.cG'_le q r (qGamXT_sub_qGam' q r h)
  have hSs : ∀ (c : LBond W.T) (hc : initialFine W.T c ∈ W.X),
      W.lbMap c hc ∈ sBondSet W.S' W.n Sb' ↔ c ∈ sBondSet W.S W.n Sb := fun c hc => (hSb c hc).symm
  obtain ⟨b, hb⟩ := P.famF₀
  obtain ⟨b', hb'⟩ := P'.famF₀
  have hbU := hb.mono_dom (𝔔' := QU) fun q r _ h => qGam'_sub_qGam G hRW0 hRWX q r h
  have hbU' := hb'.mono_dom (𝔔' := QU') fun q r _ h => qGam'_sub_qGam G hRW0 hRWX q r h
  have h₀ : ∀ K', K' = RW - 20 * W.T.L → FamTransportP W.τ W.hk W.transportD W.transportD QX (fun ω => ω.X) (fun ω => ω.X)
      (stω₀ W.hD RW RX hRW hRXW) (stK₀ hG W.hD W.hme W.heM RW RX hRW hRXW ccube cE cGam cGam'U γbF Sb)
      (uipW W.hD' (stωF W.hD' RW RX hRW hRXW) K') (uipKR hG W.hD' QU' (stKF hG W.hD' W.hme W.heM' RW RX hRW hRXW γbF Sb')
        (stωF W.hD' RW RX hRW hRXW) K' {c | c ∈ sBondSet W.S' W.n Sb'}) := by
    rintro _ rfl
    exact (W.famTransportP_uipKR hG hsm hsm' hSs hF (KΓ := RW - 20 * W.T.L) (by omega)
    (W.uip_adm hsm hsm' (QGam'_corr (hM := W.hM) (hR := W.hR) (hM' := W.hM') (hR' := W.hR') W.hL G ccube cE RX cGam RW W.n
      cGam'U))
    (fun q Φ hΦ => trunc_summable (h1 _ W.hR) hδU hbU _ _ (fun ι h => h) Φ hΦ)
    (fun q' Φ' hΦ' => trunc_summable (h1 _ W.hR') hδU hbU' _ _ (fun ι h => h) Φ' hΦ')).mono_dom hsub
  exact W.famTransport_sqrtc hSs hγr (hF.mono_dom hsub) hD (W.famTransportP_Kx hD (h₀ _ (congrArg (fun l => RW - 20 * l) W.hL))) P.contK P'.contK
    (fun j Φ => lfK_continuousOn _ _ _ _ _ _ j Φ) (fun j Φ => lfK_continuousOn _ _ _ _ _ _ j Φ)

/-- **`eq:walk-locality` for the family of `log(Γ_S(𝐔, 𝐉)/γ_r)`** of a step (`lem:logarithm-walks`), `γ_r > 0`. -/
theorem famTransport_stL (hγr : 0 < γr) :
    FamTransport W.τ W.hk W.transportD W.transportD QX (fun ω => ω.X) (fun ω => ω.X)
      (stωL hG W.hD W.hme W.heM RW RX hRW hRXW γbU Sb)
      (stKL hG W.hD W.hme W.heM RW RX hRW hRXW ccube cE cGam cGam'U γbF γbU γr Sb)
      (stωL hG W.hD' W.hme W.heM' RW RX hRW hRXW γbU Sb')
      (stKL hG W.hD' W.hme W.heM' RW RX hRW hRXW ccube cE cGam cGam'U γbF γbU γr Sb') := by
  obtain ⟨hF, hD⟩ := W.famTransport_stFD hG hRW hRXW P P' hSb hO hB hΩ hΩ' hL5 hRX hRWX hγ hδU hsz hT hsz' hT'
  have hRW0 : RW ≠ 0 := by omega
  have h1 : ∀ T : SeqDom, 12 * T.L ≤ T.R → T.L ≤ T.R * T.L ^ T.mM := fun T h =>
    (show T.L ≤ T.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hsm := W.hsm_of hsz hT
  have hsm' := W.hsm_of' hsz' hT'
  have hsub : ∀ q r, QX q r ⊆ QU q r := fun q r _ h =>
    qGam'_mono G le_rfl le_rfl P.cG'_le q r (qGamXT_sub_qGam' q r h)
  have hSs : ∀ (c : LBond W.T) (hc : initialFine W.T c ∈ W.X),
      W.lbMap c hc ∈ sBondSet W.S' W.n Sb' ↔ c ∈ sBondSet W.S W.n Sb := fun c hc => (hSb c hc).symm
  obtain ⟨b, hb⟩ := P.famF₀
  obtain ⟨b', hb'⟩ := P'.famF₀
  have hbU := hb.mono_dom (𝔔' := QU) fun q r _ h => qGam'_sub_qGam G hRW0 hRWX q r h
  have hbU' := hb'.mono_dom (𝔔' := QU') fun q r _ h => qGam'_sub_qGam G hRW0 hRWX q r h
  have h₀ : ∀ K', K' = RW - 20 * W.T.L → FamTransportP W.τ W.hk W.transportD W.transportD QX (fun ω => ω.X) (fun ω => ω.X)
      (stω₀ W.hD RW RX hRW hRXW) (stK₀ hG W.hD W.hme W.heM RW RX hRW hRXW ccube cE cGam cGam'U γbF Sb)
      (uipW W.hD' (stωF W.hD' RW RX hRW hRXW) K') (uipKR hG W.hD' QU' (stKF hG W.hD' W.hme W.heM' RW RX hRW hRXW γbF Sb')
        (stωF W.hD' RW RX hRW hRXW) K' {c | c ∈ sBondSet W.S' W.n Sb'}) := by
    rintro _ rfl
    exact (W.famTransportP_uipKR hG hsm hsm' hSs hF (KΓ := RW - 20 * W.T.L) (by omega)
    (W.uip_adm hsm hsm' (QGam'_corr (hM := W.hM) (hR := W.hR) (hM' := W.hM') (hR' := W.hR') W.hL G ccube cE RX cGam RW W.n
      cGam'U))
    (fun q Φ hΦ => trunc_summable (h1 _ W.hR) hδU hbU _ _ (fun ι h => h) Φ hΦ)
    (fun q' Φ' hΦ' => trunc_summable (h1 _ W.hR') hδU hbU' _ _ (fun ι h => h) Φ' hΦ')).mono_dom hsub
  exact W.famTransport_logc hSs hγr (hF.mono_dom hsub) hD (W.famTransportP_Kx hD (h₀ _ (congrArg (fun l => RW - 20 * l) W.hL))) P.contK P'.contK

omit P P' hSb hO hB hΩ hΩ' hL5 hRX hRWX hγ hδU hsz hT hsz' hT' in
/-- The transport of the data commutes with the adjoints of their values. -/
lemma transportD_star (f : LBond W.T → Matrix (Fin N) (Fin N) ℂ) :
    W.transportD (fun c => (f c)ᴴ) = fun c' => (W.transportD f c')ᴴ := by
  funext c'
  by_cases h : ∃ c, ∃ hc : initialFine W.T c ∈ W.X, W.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := h
    rw [W.transportD_map, W.transportD_map]
  · rw [W.transportD_nmem _ h, W.transportD_nmem _ h, Matrix.conjTranspose_zero]

omit P P' hSb hO hB hΩ hΩ' hL5 hRX hRWX hγ hδU hsz hT hsz' hT' in
/-- **The real version of a family carried on `𝔔_{ΓX}` is carried** (`lem:real-walk-families`(ii)). -/
theorem famTransport_realD {I I' : Type} {ω : I → RWalk W.hD RW} {ω' : I' → RWalk W.hD' RW}
    {K : I → Quad W.T N → (LBond W.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond W.T → Matrix (Fin N) (Fin N) ℂ)}
    {K' : I' → Quad W.T' N → (LBond W.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond W.T' → Matrix (Fin N) (Fin N) ℂ)}
    (h : FamTransport W.τ W.hk W.transportD W.transportD QX (fun ω => ω.X) (fun ω => ω.X) ω K ω' K') :
    FamTransport W.τ W.hk W.transportD W.transportD QX (fun ω => ω.X) (fun ω => ω.X) ω (realD K hG) ω' (realD K' hG) :=
  FamTransport.real (dataConj hG W.T) (dataConj hG W.T) (dataConj hG W.T') (dataConj hG W.T') (T₁ := W.transportD)
    W.transportDl (QGamXT_conj G) (fun f => W.transportD_star f) (fun f => W.transportD_star f) h

end WGrid
end GridMaps
end CoreLean
