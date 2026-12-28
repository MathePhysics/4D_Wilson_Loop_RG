module

public import CoreLean.LAConsts
public import CoreLean.LAIIF28
public import CoreLean.LAPermPair2
public import CoreLean.LAPermAgree

@[expose] public section

/-! # The functions of corresponding cubes agree at the critical configuration of a real pair

BALABAN_CORE.tex, `lem:permuted-grid-maps`, the constituents of the third kind at the step: for a real pair of the space of
`Z ⊃ Y` the critical configuration of the chart and its form are real (`choice_critical_real`); its restrictions to the boxes `□₀ ⊂ Y^{∼−2}`
are representatives with their derived configurations (`cube_inputs_layer`), and so are their images (`cube_inputs_grid`). Hence
`cubeFnsAgree_perm` applies.
* `choice_cubeFnsAgree`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  SequenceOperators LatticePaths StepCubes PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N]

theorem choice_cubeFnsAgree (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cs a Cct : ℝ, 0 < cs ∧ 0 < a ∧ 0 < Cct ∧ ∀ (Cdl : ℝ), Cdl = LAc.Cdl Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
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
      (hn1 : 1 ≤ G.n) (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S') (hmcS : Q.mc ≤ G.S'.mT)
      (hQ' : Q' = Q.transport G.S' G.hL hmM hmcS) (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
      (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hMQ : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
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
      {Z : Set (Tor (ellT G.S.L G.S.mT))} (hYZ : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Z) (q : PairOn (N := N) G.S Z)
      (hq₁ : ∀ b, q.1 b ∈ Gg.carrier)
      (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q αl₀ αl₁),
      G.CubeFnsAgree hG hmM hvd hdN hdN' h10 h10' hmn hMs hMs' Y OD OD' Q Q' E E' βo βo' cZ cZ'
        gg gg' (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
        (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
        (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
        (G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
        (G.cfgT (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
        (G.τ.transportF1 G.X (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) η := by
  obtain ⟨a, Cct, c₀, ha, hCct, hc₀, HA⟩ := cubeFnsAgree_perm hGc hconn hN R₀ hR₀ P₀ hP₀ (hG := hG)
  obtain ⟨cA, hcA, HR⟩ := choice_critical_real Gg hG hGc hconn hN R₀ P₀ hP₀
  obtain ⟨cdl, Cdl, hcdlE, hCdlE, hcdl, hCdl, HL⟩ := cube_inputs_layer Gg hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cg, Cg, rg, hcg, ⟨-, hCgE⟩, ⟨-, hrgE⟩, HG⟩ := cube_inputs_grid Gg hG hGc hconn h hh R₀ P₀ hP₀
  subst hCgE hrgE
  refine ⟨min (min cA cdl) (min (cg / (2 * Cdl)) (c₀ / (3 * Cdl))), a, Cct, by positivity, ha, hCct, ?_⟩
  intro Cd hCd G hSh hmM hvd hdN hdN' h10 h10' hmn hmnS hMs hMs' h3s Y hYR hYL OD OD' hNt hRS hRS' hΩ2 hΩ2' hLS hn1 Q Q' hmcS hQ'
    hSL hSame hϱ hMQ hβd hmc hlev hSz hMeshQ hϱ27 hTorQ hTorQ' hNj hNj' hPCq1 hPCq2 α₀ α₁ hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE E₀ κr T hET h𝒟 T'
    hET' βo βo' hβo cZ cZ' αl₀ αl₁ hαl₀ hαl₁ hsm gg gg' C₁₇ η hC₁₇ hη h16 hC1 hNtm hgg hgg' Z hYZ q hq₁ c
  obtain rfl : Cd = Cdl := hCd.trans hCdlE.symm
  -- the smallness of the pair
  have hs0 : 0 < αl₀ + αl₁ := add_pos hαl₀ hαl₁
  have hL1 : (1 : ℝ) ≤ G.S.L := by exact_mod_cast G.S.Lpos
  have hs1 := hsm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 := hsm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 := (le_div_iff₀ (by positivity)).1 (hsm.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs4 := (le_div_iff₀ (by positivity)).1 (hsm.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmM2 : 2 ≤ G.S.mM := by
    have h1 := G.hMw
    have h2 : G.S.L ^ (G.mw + 1) < G.S.L ^ G.S.mM := lt_of_lt_of_le (by have := Nat.pow_pos (n := G.mw + 1) G.S.Lpos; omega) h1
    have h3 := (Nat.pow_lt_pow_iff_right (by omega : 1 < G.S.L)).1 h2
    have := G.hmw4
    omega
  have hLL : (G.S.L : ℝ) ^ 2 ≤ (G.S.L : ℝ) ^ G.S.mM := pow_le_pow_right₀ hL1 hmM2
  have hc0 : (G.S.L : ℝ) ^ 2 * (2 * Cd * (αl₀ + αl₁)) ≤ cg := by
    have h1 := mul_le_mul_of_nonneg_right hLL (show 0 ≤ (αl₀ + αl₁) * (2 * Cd) by positivity)
    linarith only [h1, hs3]
  have hc1 : (G.S.L : ℝ) * (Cd * αl₁) ≤ cg := by
    have h1 : (G.S.L : ℝ) * (Cd * αl₁) ≤ (G.S.L : ℝ) ^ 2 * (Cd * αl₁) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 two_ne_zero) (by positivity)
    have h2 : (G.S.L : ℝ) ^ 2 * (Cd * αl₁) ≤ (G.S.L : ℝ) ^ 2 * (2 * Cd * (αl₀ + αl₁)) :=
      mul_le_mul_of_nonneg_left (by have := mul_pos hCdl hαl₀; have := mul_pos hCdl hαl₁; linarith only [mul_pos hCdl hαl₀, mul_pos hCdl hαl₁]) (by positivity)
    exact h1.trans (h2.trans hc0)
  have hc2 : (G.S.L : ℝ) ^ G.S.mM * (2 * Cd * (αl₀ + αl₁) + Cd * αl₁) ≤ c₀ := by
    have h1 : 0 ≤ (G.S.L : ℝ) ^ G.S.mM * (Cd * αl₀) := by positivity
    linarith only [h1, hs4]
  -- the representative on `Y` and its chart
  have hYcube : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT G.T.L G.T.mT))) : Set (Tor (ellT G.S.L G.S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  obtain ⟨hUG, hA'l, hPl, hA0, hrep⟩ := rep_layer_hyps_S G.S Q G.n G.hn hmc hRS hYZ hαl₀.le c.rep
  have hqd := HL G.S G.n Q hSL hSame hϱ G.hn hΩ2 hRS hmc hMQ _ hYcube αl₀ αl₁ hαl₀ hαl₁ hs2 _ _ _ hUG hA'l
    (funext fun b => (hrep b).symm) hPl hA0 c.chart
  have hqd1 := fun (k : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k})
      (h0 : cube0 G.S G.n k.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) =>
    hqd k.1 k.2 (by rw [GridMaps.gridSide_eq_piSide]; exact h0)
  obtain ⟨hcr, hfr, -⟩ := HR G Q hSL hSame hϱ hmc hRS hMQ hΩ2 hmn _ Z hYcube hYZ q hq₁ αl₀ αl₁ hαl₀ hαl₁ hs1 c
  -- the neighbourhoods of the cells of `Y`
  have h60 := sixtyP_lt h10
  have h60' := sixtyP_lt' hmM h10'
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast (show 2 * G.S.L ^ (G.S.mM + G.n) < _ by omega)
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast (show 2 * G.S.L ^ (G.S.mM + G.n) < _ by omega)
  obtain ⟨hZ, hZo⟩ := G.S.L_odd.pow (n := G.S.mM + G.n)
  have hT2 := centre_tildeNeg_map hmM hmn hmnS hvd hdN hdN' hYR hsmP hsmP' hZo.symm 2 (by omega) (by omega)
  have hCQ := HG G hSh hmM hvd hdN hdN' h10 h10' Q Q' hmcS hQ' (good_of_same hP₀ hSL hSame) hPCq1 hPCq2 hSz hMeshQ hϱ27 hTorQ hTorQ'
    hNj hNj' hSL hSame hϱ hMQ hmn hmnS hMs hMs' (by exact_mod_cast (show 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < _ by omega))
    (by exact_mod_cast (show 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < _ by omega)) hYR hT2.1 hT2.2 (by positivity) (by positivity) hc0 hc1
    _ _ _ hqd1
  exact HA G hmM hvd hdN hdN' h10 h10' hmn hmnS hMs hMs' h3s hYR OD OD' hNt hRS hΩ2 hLS hn1 Q hmcS Q' hQ' hSL hSame hϱ hMQ hβd hRS' hΩ2'
    (Or.inr hlev) hα₀ hα₁ hα₀a hα₁a (by positivity) (by positivity) hc2 E E' 𝒟 hE T hET h𝒟 T' hET' βo βo' hβo cZ cZ' gg gg' _ _ _ _ _ _
    hC₁₇ hη h16 hC1 hNtm hgg hgg' rfl (cfgT_moveC _ _) (fun _ hy μ => cfgT_map _ hy μ) (fun _ hy _ => transportF1_apply_map hy hy)
    (fun μ x _ => ⟨hcr μ x, hfr μ x⟩) hT2.1 hqd1 hCQ

end WGrid
end GridMaps
end CoreLean
