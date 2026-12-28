module

public import CoreLean.LAPermCube3
public import CoreLean.LAPermCrit1
public import CoreLean.LAPermField
public import CoreLean.LAKCube20

@[expose] public section

/-! # The functions of corresponding cubes agree at a real pair, for a grid map with a permutation of the directions

BALABAN_CORE.tex, `lem:permuted-grid-maps`, the constituents of the third kind: `CubeFnsAgree`, for the critical configurations `𝐔_c`, `𝐔_c'` of
two settings which correspond under a grid map, when the first is real on `Y^{∼−2}`, and the terms of the two families correspond at real
pairs. For fixed directions this is `hKC_grid_gauge`. For a cube `□` with `□₀ ⊂ Y^{∼−2}` and its image `□'`: both restrictions of the critical
pairs are representatives with their derived configurations (hypotheses, from `cube_inputs_layer` and `cube_inputs_grid`), so the gauges of
the cubes have the properties of `prop:cube-gauge` there; the field `𝓗'` has the bounds of `𝓗` (`fieldBounds_cube4_map`); hence `critK_line`
holds on both sides, and `KCube_grid_line` gives the equality.
* `cubeFnsAgree_perm`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit
  SequenceOperators RetainedGauge PairConcrete RetainedVariational

namespace WGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The functions of corresponding cubes agree at a real pair** (see the module documentation). -/
theorem cubeFnsAgree_perm {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct c₀ : ℝ, 0 < a ∧ 0 < Cct ∧ 0 < c₀ ∧
    ∀ (G : WGrid) (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
        3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
      (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
      (hR27 : 27 ≤ G.S.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hL15 : 15 ≤ G.S.L) (hn1 : 1 ≤ G.n)
      (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT) (Q' : PairSetting hG G.S')
      (hQ' : Q' = Q.transport G.S' G.hL hmM hmcS)
      (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
      (hR27' : 27 ≤ G.S'.R) (hΩ2' : G.S'.Ω (G.n + 2) = ∅)
      (hnn : G.τ.σ = 1 ∨ ∀ l, 4 * SequenceAverages.hS G.T + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS G.T) G.T.mT G.T.k l)
      {αt₀ αt₁ : ℝ} (hα₀ : 0 < αt₀) (hα₁ : 0 < αt₁) (hα₀a : αt₀ ≤ a) (hα₁a : αt₁ ≤ a)
      {α₀ α₁ : ℝ} (hαg₀ : 0 ≤ α₀) (hαg₁ : 0 ≤ α₁) (hsmα : (G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁) ≤ c₀)
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (𝒟 : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
      (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
        (OldTerm.triple j X z : OldTerm G.S).Mem OD →
        (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
          (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X → (∀ b, p.1 b ∈ Gg.carrier) → (∀ b, p.2 b ∈ Gg.lie) →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      {E₀ κ : ℝ} (Tm : ∀ j : ℕ, OldFamily (S := G.S) Q j αt₀ αt₁ E₀ κ) (hTm : ∀ j, E j = (Tm j).E)
      (h𝒟 : ∀ j X, (Tm j).dom.set X ⊆ 𝒟 j X)
      (Tm' : ∀ j : ℕ, OldFamily (S := G.S') Q' j αt₀ αt₁ E₀ κ) (hTm' : ∀ j, E' j = (Tm' j).E)
      (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
      (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 α₀ α₁ (baseSite G.S m k.1))
      (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
        CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 α₀ α₁ (baseSite G.S' m k.1))
      (Uc U₀ : Config N (SequenceAverages.N0 G.S)) (Fc : Form1 N (SequenceAverages.N0 G.S))
      (Uc' U₀' : Config N (SequenceAverages.N0 G.S')) (Fc' : Form1 N (SequenceAverages.N0 G.S'))
      {C₁₇ η : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hη : 0 < η) (h16 : 16 * (C₁₇ * ((G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁))) ≤ 1)
      (hC1 : Cct * (η + C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀) ≤ 1) (hNtm : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min αt₀ αt₁)
      (hgg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
        IsCubeGaugeOf Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 C₁₇ (gg m k))
      (hgg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
        IsCubeGaugeOf Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 C₁₇ (gg' m k))
      -- the critical configurations correspond, and the first is real on `Y^{∼−2}`
      (hUc : Uc = AverageHolo.moveC U₀ (aC G.S • Fc)) (hUc' : Uc' = AverageHolo.moveC U₀' (aC G.S' • Fc'))
      (hUcX : ∀ y ∈ G.X, ∀ μ, Uc' (G.τ.σ μ) (G.τ.map y) = Uc μ y) (hFX : ∀ y ∈ G.X, ∀ μ, Fc' (G.τ.σ μ) (G.τ.map y) = Fc μ y)
      (hreal : ∀ μ x, x ∈ bondsOf (fineSet G.T (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y))) μ →
        Uc μ x ∈ Gg.carrier ∧ Fc μ x ∈ Gg.lie)
      (hT2 : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
          (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
        G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)))
      -- the representatives of the cubes at the critical pairs, and their derived configurations
      (hq : ∀ c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k},
        cube0 G.S G.n c.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) →
        CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n c.1) α₀ α₁ (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1)
            (cubeCritA G.S G.n Fc c.1) ∧
          ∃ g : Site (SequenceAverages.N0 G.S) → Matˣ,
            (∀ y : BPt (derivedSeq G.S hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le (cube0 G.S G.n c.1)), g (crd G.S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ bondsOf (fineSet G.S (cube0 G.S G.n c.1)) μ →
              derivedMinimiser G.S hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n c.1) U₀ Uc μ x =
                (Uc.gauge g) μ x)
      (hq' : ∀ c : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        cube0 G.S' G.n c.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
        CubePairRep Q' (G.n + 1) hjk' (cube0 G.S' G.n c.1) α₀ α₁ (cubeCritQ hG G.S' G.n Uc' c.1) (cubeCritU G.S' G.n U₀' c.1)
            (cubeCritA G.S' G.n Fc' c.1) ∧
          ∃ g : Site (SequenceAverages.N0 G.S') → Matˣ,
            (∀ y : BPt (derivedSeq G.S' hG Q'.P Q'.mc (G.n + 1) hjk' Q'.mc_le (cube0 G.S' G.n c.1)), g (crd G.S' 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ bondsOf (fineSet G.S' (cube0 G.S' G.n c.1)) μ →
              derivedMinimiser G.S' hG Q'.P Q'.mc (G.n + 1) hjk' Q'.mc_le Q'.m₁_le (cube0 G.S' G.n c.1) U₀' Uc' μ x =
                (Uc'.gauge g) μ x),
      G.CubeFnsAgree hG hmM hvd hdN hdN' hTM hTM' hmn hMs hMs' Y OD OD' Q Q' E E' β β' cZ cZ' gg gg' Uc U₀ Fc Uc' U₀' Fc' η := by
  obtain ⟨c₀, a₁, ρ₀, C₁, hc₀, ha₁, hρ₀, hC₁, hL⟩ := critK_line Gg hG hGc hconn hN R₀ (by omega) P₀ hP₀
  obtain ⟨a₂, cr, rr, ha₂, hcr, hrr, hK⟩ := KCube_grid_line (hG := hG) hGc hconn R₀ P₀ hP₀
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min ρ₀ (min cr rr) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; exact lt_min hρ₀ (lt_min hcr hrr)
  have hρ1 : ρ ≤ ρ₀ := by rw [hρd]; exact min_le_left _ _
  have hρ2 : ρ ≤ cr := by rw [hρd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ rr := by rw [hρd]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min a₁ a₂, C₁ / ρ, c₀, lt_min ha₁ ha₂, div_pos hC₁ hρ, hc₀, ?_⟩
  intro G hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s Y hR OD OD' hNt hR27 hΩ2 hL15 hn1 Q hmcS Q' hQ' hSL hSame
    hϱ hM hβd hR27' hΩ2' hnn αt₀ αt₁ hα₀ hα₁ hα₀a hα₁a α₀ α₁ hαg₀ hαg₁ hsmα E E' 𝒟 hE E₀ κ Tm hTm h𝒟 Tm' hTm' β β' hβ cZ cZ' gg gg'
    Uc U₀ Fc Uc' U₀' Fc' C₁₇ η hC₁₇ hη h16 hC1 hNtm hgg hgg' hUc hUc' hUcX hFX hreal hT2 hq hq'
  subst hQ'
  intro Y₀ hY₀ c c' hc e H H' hPK hcar
  have hCρ : C₁ * (η + C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀) ≤ ρ := by
    rwa [div_mul_eq_mul_div, div_le_one hρ] at hC1
  have hm0 : 0 ≤ min αt₀ αt₁ := (lt_min hα₀ hα₁).le
  have hM0 : 0 ≤ min 1 (min αt₀ αt₁) := le_min zero_le_one hm0
  have hL' : (G.S'.L : ℝ) ^ G.S'.mM = (G.S.L : ℝ) ^ G.S.mM := by rw [show G.S'.L = G.S.L from G.hL, hmM]
  have hM6 : 6 ≤ G.S.L ^ G.S.mM := by
    have h1 := G.hMw
    have := Nat.one_le_pow (G.mw + 1) G.S.L G.S.Lpos
    omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  -- the cube and its image
  have hY₀Y := enl_sub hmn hY₀
  have hR₀' := YRegion.mono hR hY₀Y
  obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
  have hY₀L := Finset.mem_powerset.1 hpow
  obtain ⟨hsub, hkX, hc'⟩ := consMap3_last hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM')
    hR₀' c c' hc e
  obtain ⟨c'1, hc'1⟩ := c'
  simp only at hc'
  subst hc'
  have hd := deep_of_F3 hmn hR₀' c.1 hsub
  obtain ⟨hWX, hWW⟩ := cube0_map hmM hvd hdN hdN' hTM hTM' c.1 hd hkX
  have hP1 : (1 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have h0 : cube0 G.S G.n c.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
    have h := cube0_sub_tildeNeg G.S G.n G.mw G.hmw G.hC hmn hmk c.1 Y₀ hY₀L hsub
    rw [henl] at h
    exact h
  have h0' := cube_img_two hmM hvd hdN hdN' hTM hTM' (by rw [hmM]; exact hmn') hT2 c.1 hd hkX h0
  -- the critical pairs
  have hbox : ∀ x ∈ fineSet G.T (cube0 G.S G.n c.1), ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) →
      ofs x w ∈ G.X ∧ ∀ μ, Uc' (G.τ.σ μ) (G.τ.map (ofs x w)) = Uc μ (ofs x w) := fun x hx w hw => by
    have hxw : ofs x w ∈ G.X := deep_of_hat hmn hR₀' hsub hx w fun ν => (hw ν).trans (by linarith only [hP1])
    exact ⟨hxw, fun μ => hUcX _ hxw μ⟩
  have e1 := currentPair_push hG hWX hWW Uc Uc' hbox
  have hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' (imgIdx hmM hvd hdN hdN' c.1 hkX)) (G.τ.σ ν) (G.τ.map y) =
      pairConfig G.S (cubeCritQ hG G.S G.n Uc c.1) ν y := fun y hy ν => by
    show pairConfig G.T' (restrictPair G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX)) Uc' (current (aC G.T') hG Uc'))
      (G.τ.σ ν) (G.τ.map y) = _
    rw [e1]
    exact pairConfig_push hWX hWW (restrictPair G.T (cube0 G.S G.n c.1) Uc (current (aC G.T) hG Uc)) hy ν
  have hr1 : ∀ μ x, x ∈ bondsOf (fineSet G.T (cube0 G.S G.n c.1)) μ → Uc μ x ∈ Gg.carrier ∧ Fc μ x ∈ Gg.lie :=
    fun μ x hx => hreal μ x ⟨h0 hx.1, h0 hx.2⟩
  have hr2 : ∀ μ y, y ∈ bondsOf (fineSet G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX))) μ →
      Uc' μ y ∈ Gg.carrier ∧ Fc' μ y ∈ Gg.lie := fun μ y hy => by
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    have hy' : y ∈ bondsOf (G.τ.map '' (G.T.ef ⁻¹' cube0 G.S G.n c.1)) (G.τ.σ μ) := by rw [hWW]; exact hy
    obtain ⟨x, hx, rfl⟩ := hy'.1
    have hx2 := (supportBond_map_iff (G := G) hWX (hWX hx) μ).1 hy'
    rw [hUcX x (hWX hx) μ, hFX x (hWX hx) μ]
    exact hr1 μ x hx2
  -- the fields
  obtain ⟨H₂, hH₂⟩ : ∃ H₂ : Form1 N (SequenceAverages.N0 G.S'), H₂ = formProj hG H' := ⟨_, rfl⟩
  have hHl' : ∀ μ y, H₂ μ y ∈ Gg.lieC := fun μ y => by rw [hH₂]; exact formProj_mem hG H' μ y
  have hcar1 : ∀ z ∈ G.X, ∀ μ, H₂ (G.τ.σ μ) (G.τ.map z) = H μ z := fun z hz μ => by
    rw [hH₂]
    have h1 := hcar.1 z hz μ
    exact (congrFun (congrFun (formProj_of_mem hG (A := fun _ _ => H μ z) fun _ _ => hPK.1 μ z) (G.τ.σ μ)) (G.τ.map z) ▸ (by
      rw [formProj_apply, formProj_apply, h1]))
  have hdeep : ∀ x ∈ fineSet G.T (cube4 G.S G.n c.1), ∀ w : Fin 4 → ℤ,
      (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X :=
    fun x hx => deep_of_hat hmn hR₀' hsub (cube4_sub_cube0 G.S hmk c.1 hx)
  have h4X : ∀ x ∈ fineSet G.T (cube4 G.S G.n c.1), x ∈ G.X := fun x hx => hWX (cube4_sub_cube0 G.S hmk c.1 hx)
  have hdeep1 : ∀ x ∈ fineSet G.T (cube4 G.S G.n c.1), ∀ μ, x + CoreLean.unit _ μ ∈ G.X := fun x hx μ => by
    have h := hdeep x hx (Pi.single μ 1) fun ν => by
      by_cases hν : ν = μ
      · subst hν; rw [Pi.single_eq_same, abs_one]; linarith only [hP1]
      · rw [Pi.single_eq_of_ne hν, abs_zero]; linarith only [hP1]
    rwa [show ofs x (Pi.single μ 1) = x + CoreLean.unit _ μ by rw [AverageHolo.ofs_single, one_smul]] at h
  have hPK' : FieldBounds G.S' (cube4 G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX)) G.n
      (pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' (imgIdx hmM hvd hdN hdN' c.1 hkX))) Q.βd η H₂ :=
    fieldBounds_cube4_map hmM hvd hdN hdN' hTM hTM' c.1 hd hkX hdeep1 (fun μ x hx => hU x (h4X x hx) μ)
      (fun ν x hx => ⟨hcar1 x (h4X x hx) ν, fun μ => hcar1 _ (hdeep1 x hx μ) ν⟩) hPK.2
  rw [formProj_of_mem hG hPK.1]
  -- the first setting along the line
  obtain ⟨hrep, hder⟩ := hq c h0
  obtain ⟨ch, hw1, hdec, hb⟩ := hgg (Fin.last G.n) c
  obtain ⟨hh1, hh2, hh3, hland, hg⟩ := hb _ _ _ hrep
  obtain ⟨hD1, hF1⟩ := hL G.S Q hSL hSame hϱ hM hβd hTM hM6 G.hjk hR27 hΩ2 hL15 OD E β cZ (Fin.last G.n) G.hjk hn1 c ch hαg₀ hαg₁
    hsmα C₁₇ (gg (Fin.last G.n) c) (fun q U A => (hw1 q U A).1) hC₁₇ h16 hdec U₀ Uc Fc hUc hrep hh1 hh2 hh3 hland
    (hg (critPair_derived Q G.n G.hjk c.1 U₀ Uc _ hder)) hα₀ hα₁ (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) Tm hTm
    (fun b => (hr1 _ _ b.2).1) (fun b => (hr1 _ _ b.2).2) H η hη hPK.1 hPK.2 hNtm ρ hρ hρ1 hCρ
  -- the second setting along the line
  obtain ⟨hrep', hder'⟩ := hq' ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩ h0'
  obtain ⟨ch', hw1', hdec', hb'⟩ := hgg' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩
  obtain ⟨hh1', hh2', hh3', hland', hg'⟩ := hb' _ _ _ hrep'
  have hSL' : G.S'.L = R₀.L := G.hL.trans hSL
  have hMt : 2 * (27 + G.S'.L) * G.S'.L ^ Q.mc ≤ G.S'.L ^ G.S'.mM := by rw [show G.S'.L = G.S.L from G.hL, hmM]; exact hM
  obtain ⟨hD2, hF2⟩ := hL G.S' (Q.transport G.S' G.hL hmM hmcS) hSL' hSame hϱ hMt hβd hTM' (by rw [show G.S'.L = G.S.L from G.hL, hmM]; exact hM6)
    hjk' hR27' hΩ2' (by rw [show G.S'.L = G.S.L from G.hL]; exact hL15) OD' E' β' cZ' (Fin.last G.n) hjk' hn1
    ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩ ch' hαg₀ hαg₁ (by rw [hL']; exact hsmα) C₁₇ (gg' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩)
    (fun q U A => (hw1' q U A).1) hC₁₇ (by rw [hL']; exact h16) hdec' U₀' Uc' Fc' hUc' hrep' hh1' hh2' hh3' hland'
    (hg' (critPair_derived (Q.transport G.S' G.hL hmM hmcS) G.n hjk' _ U₀' Uc' _ hder')) hα₀ hα₁ (hα₀a.trans (min_le_left _ _))
    (hα₁a.trans (min_le_left _ _)) Tm' hTm'
    (fun b => (hr2 _ _ b.2).1) (fun b => (hr2 _ _ b.2).2) H₂ η hη hHl' hPK' (by rw [show G.S'.L = G.S.L from G.hL, hNt]; exact hNtm) ρ hρ hρ1
    (by rw [hL']; exact hCρ)
  have hE₀ : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y₀) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X → (∀ b, p.1 b ∈ Gg.carrier) → (∀ b, p.2 b ∈ Gg.lie) →
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z := fun j X z hMj hXY =>
    hE j X z hMj fun x hx => by
      obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 (hXY x hx)
      exact Set.mem_iUnion₂.2 ⟨d, hY₀Y hd, hxd⟩
  subst hH₂
  exact hK G hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s hR₀' c.1 c.2 hsub hkX hc'1 OD OD' hNt Q hmcS hSL hSame hϱ hM hβd
    hα₀ hα₁ (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) E E' 𝒟 hE₀
    (fun j _ _ => ⟨E₀, κ, Tm j, Tm' j, hTm j, hTm' j, h𝒟 j⟩) cZ cZ' hnn hR27 hΩ2 hL15 hβ
    (pairConfig G.S (cubeCritQ hG G.S G.n Uc c.1)) (pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' (imgIdx hmM hvd hdN hdN' c.1 hkX)))
    _ H _ _ (formProj hG H') _
    (fun μ x hx => ⟨hU x (h4X x hx.1) μ, hcar1 x (h4X x hx.1) μ,
      cubeStep_zeta hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s c.1 c.2 hkX hc'1 fun w hw =>
        hdeep x hx.1 w fun ν => (hw ν).trans (by linarith only [hP1])⟩)
    ((mul_le_of_le_one_right hρ.le (min_le_left _ _)).trans hρ3) (mul_le_mul hρ2 (min_le_right _ _) hM0 hcr.le)
    hPK.1 hHl' hD1 hD2 hF1 fun t ht τ hτ => (hF2 t ht τ hτ).2

end WGrid
end GridMaps
end CoreLean

end
