module

public import CoreLean.LAPermDirect2
public import CoreLean.LAPermChoice

@[expose] public section

/-! # The inputs of the potential of the step at a real pair

BALABAN_CORE.tex, `lem:permuted-grid-maps`. The conditions on the functions which the transport of the potential under a grid map with permuted directions
needs (`VspaceDef_grid`), for a real pair of the space of `Z ⊃ Y^∼`, besides the goodness of the averages (`choice_good`) and of the
gauge-fixing terms (`gaugeGood_quad`): the agreement of the functions of corresponding
cubes (`choice_cubeFnsAgree`), and the agreement of the derivatives of the old terms (`directFnsAgree_perm`).
* `perm_inputs`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  SequenceOperators LatticePaths StepCubes PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N]

theorem perm_inputs (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cs a Cct cd : ℝ, 0 < cs ∧ 0 < a ∧ 0 < Cct ∧ 0 < cd ∧ ∀ (Cdl : ℝ), Cdl = LAc.Cdl Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ∀ (G : WGrid) (hSh : hS G.S = h) (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmnS : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
        3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hYR : YRegion G Y)
      (hYL : Y ⊆ (lat_piSide_finite (S := G.T) hmn).toFinset)
      (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
      (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hΩ2' : G.S'.Ω (G.n + 2) = ∅) (hLS : 15 ≤ G.S.L)
      (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S') (hmcS : Q.mc ≤ G.S'.mT)
      (hQ' : Q' = Q.transport G.S' G.hL hmM hmcS) (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
      (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hMQ : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb) (hβd0 : 0 ≤ Q.βd)
      (hSL' : G.S'.L = R₀.L) (hSame' : Q'.P.SameNumbers P₀) (hϱ' : Q'.P.ϱ ≤ Q'.layer.ϱb)
      (hMQ' : 2 * (27 + G.S'.L) * G.S'.L ^ Q'.mc ≤ G.S'.L ^ G.S'.mM) (hβQ : Q'.βd = Q.βd) (hmnS' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hML2 : G.S.L ^ 2 ≤ G.S.L ^ G.S.mM) (hML2' : G.S'.L ^ 2 ≤ G.S'.L ^ G.S'.mM)
      (hN4 : 4 * (G.T.L ^ G.n + 2) < SequenceAverages.N0 G.T) (hN4' : 4 * (G.T'.L ^ G.n + 2) < SequenceAverages.N0 G.T')
      (Tc : Finset (OldTerm G.S)) (hTc : ∀ τ, τ ∈ Tc ↔ τ.Mem OD)
      (hmc : Q.mc ≤ G.S.mM)
      (hlev : ∀ l, 4 * SequenceAverages.hS G.T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS G.T) G.T.mT G.T.k l)
      (hSz : GridSizesA G G.S.mM Q.mc (G.n + 1) Q.P.m₁) (hMeshQ : G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc)
      (hϱ27 : Q.P.ϱ ≤ ((27 * G.S.L ^ Q.mc : ℕ) : ℝ)) (hTorQ : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T.mT)
      (hTorQ' : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T'.mT)
      (hNj : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T)
      (hNj' : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T')
      (hPCq1 : (WGrid.cubeC Gg hG hGc hconn h hh).2.1 * Q.P.C_d * Q.P.aV1' ≤
        Q.P.C_d' * min Q.P.aV1 (WGrid.cubeC Gg hG hGc hconn h hh).2.2)
      (hPCq2 : (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * ((WGrid.cubeC Gg hG hGc hconn h hh).2.1 * Q.P.C_d * Q.P.aV1')) ≤
        (WGrid.cubeC Gg hG hGc hconn h hh).1 * Q.P.C_d')
      {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (𝒟 : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
      (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
        (OldTerm.triple j X z : OldTerm G.S).Mem OD →
        (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
          (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X → (∀ b, p.1 b ∈ Gg.carrier) → (∀ b, p.2 b ∈ Gg.lie) →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      {E₀ κr : ℝ} (T : ∀ j : ℕ, OldFamily (S := G.S) Q j α₀ α₁ E₀ κr) (hET : ∀ j, E j = (T j).E)
      (h𝒟 : ∀ j X, (T j).dom.set X ⊆ 𝒟 j X)
      (T' : ∀ j : ℕ, OldFamily (S := G.S') Q' j α₀ α₁ E₀ κr) (hET' : ∀ j, E' j = (T' j).E)
      (βo βo' : ℕ → ℝ) (hβo : ∀ j, βo' j = βo j)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
      {αl₀ αl₁ : ℝ} (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsm : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ cs)
      (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) (baseSite G.S m k.1))
      (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
        CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁) (baseSite G.S' m k.1))
      {C₁₇ η : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hη : 0 < η)
      (h16 : 16 * (C₁₇ * ((G.S.L : ℝ) ^ G.S.mM * (2 * Cdl * (αl₀ + αl₁) + Cdl * αl₁))) ≤ 1)
      (hC1 : Cct * (η + C₁₇ * (G.S.L : ℝ) ^ G.S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1) (hNtm : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min α₀ α₁)
      (hgg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
        IsCubeGaugeOf Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 C₁₇ (gg m k))
      (hgg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
        IsCubeGaugeOf Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 C₁₇ (gg' m k))
      (hηd : 6 * η < cd * min α₀ α₁) (h6 : 6 * αl₀ ≤ G.S.L * α₀) (h2 : 2 * αl₁ ≤ G.S.L * α₁)
      {Z : Set (Tor (ellT G.S.L G.S.mT))} {Z' : Set (Tor (ellT G.S'.L G.S'.mT))} (hZq : fineSet G.T Z ⊆ G.X)
      (hZq' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (hYZ : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Z)
      (hYZ' : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ Z')
      (hZc : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (G.n + 1)) Z)
      (hZc' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1)) Z') (q : PairOn (N := N) G.S Z)
      (hq₁ : ∀ b, q.1 b ∈ Gg.carrier) (hq₂ : ∀ b, q.2 b ∈ Gg.lie)
      (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q αl₀ αl₁)
      (harg : ∀ j X z, (OldTerm.triple j X z).Mem OD → hatCells G.S G.n G.mw G.hmw G.hC hmn X ⊆ Y →
        (restrictPairTo G.S Z X q, restrictRealTo G.S Z X c.Ux) ∈ (T j).dom.arg X)
      (harg' : ∀ j X z, (OldTerm.triple j X z).Mem OD' → hatCells G.S' G.n G.mw G.hmw' G.hC' hmnS' X ⊆ Y.image G.cellMap →
        (restrictPairTo G.S' Z' X (pairPush hZq hZq' q), restrictRealTo G.S' Z' X (pairPush (N := N) hZq hZq' (c.Ux, c.A'X)).1) ∈ (T' j).dom.arg X)
      (_ : PairSpaceRep Q' (G.n + 1) Z' αl₀ αl₁ αl₀ (pairPush hZq hZq' q) (pairPush (N := N) hZq hZq' (c.Ux, c.A'X)).1
        (pairPush (N := N) hZq hZq' (c.Ux, c.A'X)).2),
      (1 ≤ G.n → G.CubeFnsAgree hG hmM hvd hdN hdN' h10 h10' hmn hMs hMs' Y OD OD' Q Q' E E' βo βo' cZ cZ'
        gg gg' (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
        (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
        (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
        (G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
        (G.cfgT (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
        (G.τ.transportF1 G.X (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) η) ∧
      G.DirectFnsAgree hG hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G h10) (hsm11_of' G hmM h10') Y OD Tc E E'
        hZq hZq' q (supportedConfigValue G.S (fineSet G.S Z) c.Ux) Q.βd (2 * η) := by
  obtain ⟨cs, a, Cct, hcs, ha, hCct, HK⟩ := choice_cubeFnsAgree Gg hG hGc hconn hN R₀ hR₀ P₀ hP₀ h hh
  obtain ⟨a', cd, ha', hcd, HD⟩ := directFnsAgree_perm hG hGc hconn R₀ P₀ hP₀
  refine ⟨cs, min a a', Cct, cd, hcs, lt_min ha ha', hCct, hcd, ?_⟩
  intro Cd hCd G hSh hmM hvd hdN hdN' h10 h10' hmn hmnS hMs hMs' h3s Y hYR hYL OD OD' hNt hRS hRS' hΩ2 hΩ2' hLS Q Q' hmcS hQ'
    hSL hSame hϱ hMQ hβd hβd0 hSL' hSame' hϱ' hMQ' hβQ hmnS' hML2 hML2' hN4 hN4' Tc hTc hmc hlev hSz hMeshQ hϱ27 hTorQ hTorQ' hNj
    hNj' hPCq1 hPCq2 α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE E₀ κr T hET h𝒟 T' hET' βo βo' hβo cZ cZ' αl₀ αl₁ hαl₀ hαl₁ hsm gg gg' C₁₇ η hC₁₇ hη
    h16 hC1 hNtm hgg hgg' hηd h6 h2 Z Z' hZq hZq' hYZ hYZ' hZc hZc' q hq₁ hq₂ c harg harg' hrep'
  refine ⟨?_, ?_⟩
  · intro hn1
    exact HK Cd hCd G hSh hmM hvd hdN hdN' h10 h10' hmn hmnS hMs hMs' h3s hYR hYL OD OD' hNt hRS hRS' hΩ2 hΩ2' hLS hn1 Q Q' hmcS hQ'
      hSL hSame hϱ hMQ hβd hmc hlev hSz hMeshQ hϱ27 hTorQ hTorQ' hNj hNj' hPCq1 hPCq2 hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
      (hα₁a.trans (min_le_left _ _)) E E' 𝒟 hE T hET h𝒟 T' hET' βo βo' hβo cZ cZ' hαl₀ hαl₁ hsm gg gg' hC₁₇ hη
      h16 hC1 hNtm hgg hgg' hYZ q hq₁ c
  · exact HD G hmM hvd hdN hdN' hmn hmnS hmnS' hMs hMs' (hsm11_of G h10) (hsm11_of' G hmM h10') h3s hYR OD OD' hNt Tc hTc Q Q' hSL hSL'
      hSame hSame' hϱ hϱ' hMQ hMQ' hβd0 hβQ hRS hRS' hΩ2 hΩ2' hML2 hML2' hN4 hN4' hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
      (hα₁a.trans (min_le_right _ _)) E E' T hET T' hET'
      (fun j X z h1 h2 h3 h4 p hp => hE j X z h1 h2 h3 h4 p (h𝒟 j X hp)) hZq hZq' q hq₁ hq₂ hZc hYZ hZc' hYZ' hαl₀.le hαl₁.le h6 h2 c.Ux c.A'X
      c.rep harg _ _ hrep' harg' _ (supportedConfigValue G.S' (fineSet G.S' Z') (pairPush (N := N) hZq hZq' (c.Ux, c.A'X)).1)
      (supportedConfigValue_isGField G.S Gg (fineSet G.S Z) c.Ux c.rep.real_mem)
      (supportedConfigValue_isGField G.S' Gg (fineSet G.S' Z') _ hrep'.real_mem) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun μ x hx => pairConfig_push hZq hZq' (c.Ux, c.A'X) hx μ) (by linarith only [hηd])

end WGrid
end GridMaps
end CoreLean
