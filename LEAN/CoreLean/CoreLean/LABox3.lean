module

public import CoreLean.GridDG29
public import CoreLean.LAActionMap
public import CoreLean.LASrcTransport
public import CoreLean.LABox2
public import CoreLean.LAPairPush

@[expose] public section

/-! # The box functions of corresponding terms

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the terms `𝐄^{(j)}` of the domains in `Y`
correspond by the hypothesis", for the box function `𝖥̃^Z_τ` of a term treated by its box (`boxFn`).

* `currentPair_push`: for configurations `V`, `V'` which correspond on the boxes of the radius `4` about the fine sites
  of `X`, the restriction of `(V', J(V'))` to `X' = τ(X)` is the transport of that of `(V, J(V))` (`pairPush`): the
  first entries bond by bond (`scv_pushTo`), the currents by `current_agree` (the current reads the configuration
  within distance `4`).
* `nearTerm_map`: the triple `(j, X, z)`: `𝖥̃'(B') = 𝐄'(X', (e^{ia₀𝓗'(B')}, J)|_{X'}, z') = 𝐄(X, (e^{ia₀𝓗(B)}, J)|_X, z)`, under
  the correspondence of the old families at the pairs on `X` (the hypothesis of the proposition, in the form of
  `KDirect_carried`) and of the configurations `e^{ia₀𝓗}` of the charts on the boxes about the sites of `X`.
* `actionW_map`: the action term `(j, z)`: `A(h^{(j)}_{z'}, e^{ia₀𝓗'(B')}) = A(h^{(j)}_z, e^{ia₀𝓗(B)})`, when the configurations
  correspond on the boxes of the radius `3` about the sites at which the weight does not vanish and the weights correspond
  there.
* `zoneE_map`: `e^{ia₀𝓗'(B')}` at `τx` is `e^{ia₀𝓗(B)}` at `x`, given the forms there (`zoneH_map`).
* `actionW_hBase_map`: the action term of the base site `z` and of its image, from `actionW_map` with the cube `X'` of `z`
  (`hBase` vanishes off it, `hBase_ne_zero`; the cubes correspond, `cubeX_map`; the weights correspond, `hBase_map`).
* `currentPair_push`, `nearTerm_map`, `actionW_map`, `zoneE_map`, `actionW_hBase_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex
  BlockFormDirichlet.LayerBump LatticePaths RetainedSmallField RetainedVariational RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable {G : WGrid}

/-- **The restricted pairs of configurations which correspond near `X` correspond** (see the module documentation). -/
theorem currentPair_push {GG : GaugeGroup N} (hG : GG.LieInput) {X : Set (Tor (ellT G.T.L G.T.mT))}
    {X' : Set (Tor (ellT G.T'.L G.T'.mT))} (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X')
    (V : Config N (SequenceAverages.N0 G.T)) (V' : Config N (SequenceAverages.N0 G.T'))
    (hbox : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) →
      ofs x w ∈ G.X ∧ ∀ μ, V' (G.τ.σ μ) (G.τ.map (ofs x w)) = V μ (ofs x w)) :
    restrictPair G.T' X' V' (current (aC G.T') hG V') =
      pairPush hXX hXX' (restrictPair G.T X V (current (aC G.T) hG V)) := by
  have hA : ∀ x ∈ fineSet G.T X, AgreeP G.τ.σ V V' x (G.τ.map x) 4 := fun x hx w hw μ => by
    rw [← G.map_ofs4 (hXX hx) hw (hbox x hx w hw).1]
    exact (hbox x hx w hw).2 μ
  have hpre : ∀ (μ : Fin 4) (y : Site (SequenceAverages.N0 G.T')), y ∈ bondsOf (fineSet G.T' X') (G.τ.σ μ) →
      ∃ x, x ∈ bondsOf (fineSet G.T X) μ ∧ G.τ.map x = y := fun μ y hy => by
    rw [← hXX'] at hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    exact ⟨x, (supportBond_map_iff hXX (hXX hx) μ).1 hy, rfl⟩
  refine Prod.ext ?_ ?_
  · funext b'
    obtain ⟨⟨μ, y⟩, hy⟩ := b'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨x, hxb, rfl⟩ := hpre μ y hy
    have hv := G.scv_pushTo hXX hXX' (restrictSupport G.T (fineSet G.T X) V) μ x hxb
    have hb' : (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (fineSet G.T' X') := hy
    have hb : (μ, x) ∈ supportBondSet G.T (fineSet G.T X) := hxb
    unfold supportedConfigValue at hv
    rw [dif_pos hb', dif_pos hb] at hv
    show restrictSupport G.T' (fineSet G.T' X') V' ⟨(G.τ.σ μ, G.τ.map x), hy⟩ =
      G.pushTo hXX hXX' (restrictSupport G.T (fineSet G.T X) V) ⟨(G.τ.σ μ, G.τ.map x), hb'⟩
    rw [hv]
    show V' (G.τ.σ μ) (G.τ.map x) = V μ x
    have he := (hbox x hxb.1 0 (fun i => by simp)).2 μ
    rwa [ofs_zero] at he
  · funext b'
    obtain ⟨⟨μ, y⟩, hy⟩ := b'
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    obtain ⟨x, hxb, rfl⟩ := hpre μ y hy
    have hxX := hXX hxb.1
    show current (aC G.T') hG V' (G.τ.σ μ) (G.τ.map x) =
      G.τ.transportF1 (fineSet G.T X) (formValue G.T X (restrictForm G.T X (current (aC G.T) hG V))) (G.τ.σ μ) (G.τ.map x)
    rw [transportF1_apply_map hxX hxb.1]
    have hb : (μ, x) ∈ supportBondSet G.T (fineSet G.T X) := hxb
    unfold formValue
    rw [dif_pos hb]
    show _ = current (aC G.T) hG V μ x
    rw [show aC G.T' = aC G.T from G.aC_eq]
    exact current_agreeP hG _ (hA x hxb.1) μ

/-- **`e^{ia₀𝓗}` of the charts of corresponding boxes at corresponding sites**, given the forms there. -/
theorem zoneE_map {GG : GaugeGroup N} {hG : GG.LieInput} {j j' : ℕ} {Q : PairSetting hG G.S}
    {Q' : PairSetting hG G.S'} {Z : Set (Tor (ellT G.S.L G.S.mT))} {Z' : Set (Tor (ellT G.S'.L G.S'.mT))}
    {hj : j ≤ G.S.k} {hj' : j' ≤ G.S'.k} (c : ZoneChart G.S Q Z j hj) (c' : ZoneChart G.S' Q' Z' j' hj')
    (B : LBond (zoneT G.S Q Z j hj) → Mat) (B' : LBond (zoneT G.S' Q' Z' j' hj') → Mat)
    {x : Site (SequenceAverages.N0 G.T)} {μ : Fin 4} (hH : zoneH c' B' (G.τ.σ μ) (G.τ.map x) = zoneH c B μ x) :
    zoneE (S := G.S') c' B' (G.τ.σ μ) (G.τ.map x) = zoneE (S := G.S) c B μ x := by
  unfold zoneE
  rw [zoneOne_value, zoneOne_value]
  show expU (Complex.I • (aC G.S' • zoneH c' B' (G.τ.σ μ) (G.τ.map x))) * 1 = expU (Complex.I • (aC G.S • zoneH c B μ x)) * 1
  rw [hH, show aC G.S' = aC G.S from G.aC_eq]

/-- **The box functions of corresponding triples agree** (see the module documentation). -/
theorem nearTerm_map {GG : GaugeGroup N} {hG : GG.LieInput} {j j' : ℕ} {Q : PairSetting hG G.S}
    {Q' : PairSetting hG G.S'} {Z : Set (Tor (ellT G.S.L G.S.mT))} {Z' : Set (Tor (ellT G.S'.L G.S'.mT))}
    {hj : j ≤ G.S.k} {hj' : j' ≤ G.S'.k} (c : ZoneChart G.S Q Z j hj) (c' : ZoneChart G.S' Q' Z' j' hj')
    (E : TermFamily (N := N) G.T) (E' : TermFamily (N := N) G.T')
    {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))} (hXX : fineSet G.T X ⊆ G.X)
    (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') (z : Tor (ellT G.T.L G.T.mT)) (z' : Tor (ellT G.T'.L G.T'.mT))
    (B : LBond (zoneT G.S Q Z j hj) → GG.lieCSubmodule hG) (B' : LBond (zoneT G.S' Q' Z' j' hj') → GG.lieCSubmodule hG)
    (hE : E' X' (pairPush hXX hXX' (restrictPair G.S X (zoneE (S := G.S) c (dataL hG _ B))
        (current (aC G.S) hG (zoneE (S := G.S) c (dataL hG _ B))))) z' =
      E X (restrictPair G.S X (zoneE (S := G.S) c (dataL hG _ B))
        (current (aC G.S) hG (zoneE (S := G.S) c (dataL hG _ B)))) z)
    (hbox : ∀ x ∈ fineSet G.T X, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ G.X ∧
      ∀ μ, zoneE (S := G.S') c' (dataL hG _ B') (G.τ.σ μ) (G.τ.map (ofs x w)) = zoneE (S := G.S) c (dataL hG _ B) μ (ofs x w)) :
    nearTerm c' E' X' z' B' = nearTerm c E X z B := by
  unfold nearTerm
  have h := currentPair_push hG hXX hXX' (zoneE (S := G.S) c (dataL hG _ B)) (zoneE (S := G.S') c' (dataL hG _ B'))
    hbox
  show E' X' (restrictPair G.T' X' (zoneE (S := G.S') c' (dataL hG _ B'))
      (current (aC G.T') hG (zoneE (S := G.S') c' (dataL hG _ B')))) z' = _
  rw [h]
  exact hE

/-- **The weighted actions of corresponding configurations agree** when the configurations correspond on the boxes of
the radius `3` about the sites at which the weights do not vanish, and the weights correspond there. -/
theorem actionW_map {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X)
    (ζ : Site (SequenceAverages.N0 G.T) → ℝ) (ζ' : Site (SequenceAverages.N0 G.T') → ℝ)
    (V : Config N (SequenceAverages.N0 G.T)) (V' : Config N (SequenceAverages.N0 G.T'))
    (hζ0 : ∀ x, x ∉ W → ζ x = 0) (hζ0' : ∀ y, (∀ x ∈ W, G.τ.map x ≠ y) → ζ' y = 0)
    (hζ : ∀ x ∈ W, ζ' (G.τ.map x) = ζ x)
    (hbox : ∀ x ∈ W, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3) → ofs x w ∈ G.X ∧
      ∀ μ, V' (G.τ.σ μ) (G.τ.map (ofs x w)) = V μ (ofs x w)) :
    actionW ζ' V' = actionW ζ V := by
  classical
  unfold actionW
  refine G.sum_transport hW _ _ (fun x hx => ?_) (fun y hy => ?_) (fun x hxW => ?_)
  · by_contra hW'
    apply hx
    rw [hζ0 x hW']; simp
  · by_contra hW'
    apply hy
    rw [hζ0' y fun x hx h => hW' ⟨x, hx, h⟩]; simp
  · have hA : AgreeP G.τ.σ V V' x (G.τ.map x) 3 := fun w hw μ => by
      rw [← G.map_ofs4 (hW hxW) (fun i => (hw i).trans (by norm_num)) (hbox x hxW w hw).1]
      exact (hbox x hxW w hw).2 μ
    refine (sum_lt_comp_perm (fun μ ν => (ζ' (G.τ.map x) : ℂ) * actionTerm V' μ ν (G.τ.map x)) (fun μ ν => by
      rw [actionTerm_comm V' μ ν]) G.τ.σ).symm.trans
      (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
    split_ifs
    · unfold actionTerm
      rw [hζ x hxW, plaq_agreeP hA μ ν]
    · rfl

/-- **The action terms of corresponding base sites agree** for configurations which correspond on the boxes of the
radius `3` about the sites of the cube `X'` of `z`. -/
theorem actionW_hBase_map (j : ℕ) (z : Site (SequenceAverages.N0 G.T))
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ j : ℕ) : ℤ) + 1) → ofs z w ∈ G.X)
    (hsm : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (((G.S.L ^ j : ℕ) : ℤ) + 1) < (SequenceAverages.N0 G.T' : ℤ))
    (V : Config N (SequenceAverages.N0 G.T)) (V' : Config N (SequenceAverages.N0 G.T'))
    (hbox : ∀ x ∈ DirectAction.cubeX G.T.L j z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 3) → ofs x w ∈ G.X ∧
      ∀ μ, V' (G.τ.σ μ) (G.τ.map (ofs x w)) = V μ (ofs x w)) :
    actionW (hBase G.T'.L j (G.τ.map z)) V' = actionW (hBase G.T.L j z) V := by
  have hW : DirectAction.cubeX G.T.L j z ⊆ G.X := fun x hx => by
    have := (hbox x hx 0 fun i => by simp).1
    rwa [ofs_zero] at this
  have hz : z ∈ G.X := by
    have := hdeep 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [ofs_zero] at this
  have hcube := G.cubeX_map j hdeep hsm hsm'
  refine actionW_map hW _ _ V V' (fun x hx => ?_) (fun y hy => ?_) (fun x hx => hBase_map j hz (hW hx)) hbox
  · by_contra h
    exact hx fun μ => by have := hBase_ne_zero G.T.Lpos h μ; omega
  · by_contra h
    have hy' : y ∈ DirectAction.cubeX G.T'.L j (G.τ.map z) := fun μ => by
      have := hBase_ne_zero G.T'.Lpos h μ; omega
    rw [← hcube] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact hy x hx rfl

end WGrid
end GridMaps
end CoreLean

end
