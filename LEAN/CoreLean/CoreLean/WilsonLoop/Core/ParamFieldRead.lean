module

public import CoreLean.LAExpansion2
public import CoreLean.ParamLocalisationE
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# The parameters which the field with parameters reads

For the constituents of `lem:ranged-constituents` a function reads the field `ℋ_n(s; 𝔟)` outside its centre
(`prop:cauchy-potentials`(iv), Core, `BALABAN_CORE.tex`). "The form at parameters which vanish outside a set `σ`
vanishes at the bonds whose first end lies outside `Z(σ) ⊂ Y(σ) = X̂ ∪ ⋃σ`, and its restriction to a connected
component of `Y(σ)` depends on the parameters of the cubes of that component only."

* `splitBy_reach_from`: the union of the cells joined inside `Y(σ)` to a set `R` of its cells splits `Y(σ)`.
* `paramField_eq_zero_off`: the field at parameters which vanish outside `ρ` is zero outside `Y(ρ)`.
* `paramField_congr_reach`: its restriction to the cells joined to `R` inside `Y(ρ)` depends on the parameters of
  these cells only.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open WalkFamilies Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  SequenceOperators Transports Filter Topology ParamExp

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- **The cells joined to `R` inside `Y(σ)` split `Y(σ)`**, for a set `R` of cells of `Y(σ)`. -/
theorem splitBy_reach_from {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Ycells σ R : Set Torus}
    (hYL : Ycells ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n)) (hσL : σ ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hR' : R ⊆ Ycells ∪ σ) :
    SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n (⋃ c ∈ Ycells, cell (piSide (S := S) m n) c) σ)
      (S.ef ⁻¹' Y0Set (S := S) m n R (Ycells ∪ σ)) := by
  have hL : Ycells ∪ σ ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n) := Set.union_subset hYL hσL
  have e : YSigma (S := S) m n (⋃ c ∈ Ycells, cell (piSide (S := S) m n) c) σ =
      YSigma (S := S) m n (⋃ c ∈ R, cell (piSide (S := S) m n) c) (Ycells ∪ σ) := by
    unfold YSigma
    congr 1
    rw [Set.biUnion_union]
    refine (Set.union_eq_self_of_subset_left (Set.iUnion₂_subset fun c hc => ?_)).symm
    rw [← Set.biUnion_union]
    exact Set.subset_biUnion_of_mem (u := fun c => cell (piSide (S := S) m n) c) (hR' hc)
  rw [e]
  exact splitBy_reach hmn (hR'.trans hL) hL rfl

/-- **The field at parameters which vanish outside `ρ` is zero outside `Y(ρ)`** (`prop:parameter-field`(iii)). -/
theorem paramField_eq_zero_off {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hMono : PFMono hG m n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (σ₀ : Finset Torus) (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (v : Q4) (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (𝔟 : LBond S → Mat) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂)
    (ρ : Finset σ₀) (t : σ₀ → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κ₁)
    (ht0 : ∀ c ∉ ρ, t c = 0) {x : Site (SequenceAverages.N0 S)} (hx : x ∉ YSigma (S := S) m n Yc (finT ρ))
    (μ : Fin 4) :
    (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ t) (Quad.move U v)
      (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val μ x = 0 := by
  rw [hMono σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s ρ t ht ht0]
  have hsub : (finT ρ : Set Torus) ⊆ (σ₀ : Set Torus) := Finset.coe_subset.2 (finT_sub ρ)
  obtain ⟨-, hiii, -⟩ := hPF (finT ρ) (hsub.trans hσ₀) U (fun c => t ⟨c.val, finT_sub ρ c.prop⟩) v hv hskew
    (hadm.mono (YSigma_mono (S := S) (m := m) (n := n) (Yc := Yc) hsub)) fun c => ht _
  refine (hiii (rowsOf (ZSigma hD m n Yc (finT ρ)) 𝔟) (fun c => h𝔟 c.val) (h𝔟s _ (finT_sub ρ))).1 μ x ?_
  rintro ⟨q, -, hq, y, hy, hyx⟩
  have h1 := hq (enl_mono q (by norm_num : 4 ≤ 9) hy)
  refine hx ?_
  simp only [YSigma, Set.mem_preimage] at h1 ⊢
  rwa [← hyx]

/-- **The restriction of the field to the cells joined to `R` inside `Y(ρ)` depends on the parameters of these cells
only** (`prop:parameter-field`(iv)), for parameters which vanish outside `ρ`. -/
theorem paramField_congr_reach {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hMono : PFMono hG m n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (σ₀ : Finset Torus) (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (v : Q4) (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (𝔟 : LBond S → Mat) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂)
    (hmn : m + n ≤ S.mT + S.k) {Ycells : Set Torus}
    (hYL : Ycells ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n)) (hYc : Yc = ⋃ c ∈ Ycells, cell (piSide (S := S) m n) c)
    (ρ : Finset σ₀) {R : Set Torus} (hR' : R ⊆ Ycells ∪ (finT ρ : Set Torus)) (t t' : σ₀ → ℂ)
    (ht : ∀ c, ‖t c‖ < Real.exp κ₁) (ht' : ∀ c, ‖t' c‖ < Real.exp κ₁) (ht0 : ∀ c ∉ ρ, t c = 0)
    (ht0' : ∀ c ∉ ρ, t' c = 0)
    (htt : ∀ c ∈ ρ, c.val ∈ reachCells (S := S) m n R (Ycells ∪ (finT ρ : Set Torus)) → t c = t' c) :
    formP (Y0Set (S := S) m n R (Ycells ∪ (finT ρ : Set Torus)))
        (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ t') (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val =
      formP (Y0Set (S := S) m n R (Ycells ∪ (finT ρ : Set Torus)))
        (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ t) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val := by
  have hm := hMono σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s ρ
  rw [hm t ht ht0, hm t' ht' ht0']
  have hsub : (finT ρ : Set Torus) ⊆ (σ₀ : Set Torus) := Finset.coe_subset.2 (finT_sub ρ)
  have hσL : (finT ρ : Set Torus) ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n) := fun c hc => (hσ₀ (hsub hc)).1
  have hadm' := hadm.mono (YSigma_mono (S := S) (m := m) (n := n) (Yc := Yc) hsub)
  obtain ⟨-, -, -, hiv, -⟩ := hPF (finT ρ) (hsub.trans hσ₀) U (fun c => t ⟨c.val, finT_sub ρ c.prop⟩) v hv hskew
    hadm' fun c => ht _
  have h𝔟ρ := h𝔟s _ (finT_sub ρ)
  refine hiv _ U (fun c => t' ⟨c.val, finT_sub ρ c.prop⟩) v hv hskew hadm' (fun c => ht' _) ?_
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ (fun c hc hcC => ?_) _ _ (fun c => h𝔟 c.val) (fun c => h𝔟 c.val) h𝔟ρ h𝔟ρ rfl
  · rw [hYc]
    exact splitBy_reach_from hmn hYL hσL hR'
  · obtain ⟨x, hxC, hxc⟩ := hcC
    obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 hxC
    have hdL : d ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n) := by
      obtain ⟨c₀, hc₀, hpath⟩ := hd
      rcases Relation.ReflTransGen.cases_tail hpath with h | ⟨b, -, hb⟩
      · rw [h]; exact (Set.union_subset hYL hσL) (hR' hc₀)
      · exact hb.2.1.elim (fun h => Set.union_subset hYL hσL (hR' h)) fun h => Set.union_subset hYL hσL h
    obtain rfl := cell_unique hmn hdL hc.1 hxd hxc
    by_cases hdρ : d ∈ finT ρ
    · simp only [extendParam, hdρ, dite_true]
      obtain ⟨d', hd', rfl⟩ := Finset.mem_map.1 hdρ
      exact htt d' hd' hd
    · simp only [extendParam, hdρ, dite_false]

end CoreLean.WilsonLoop

end
