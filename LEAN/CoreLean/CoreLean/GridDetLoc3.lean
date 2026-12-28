module

public import CoreLean.DetAnal
public import CoreLean.ParamExpFace
public import CoreLean.GridDetLoc2

@[expose] public section

/-! # The determinant terms under grid maps (`cor:determinant-locality`, D6)

* The corner value of `t ↦ l_b(1_A t)` at `1_σ`, `σ ⊂ A`, is `l_b(1_σ)` (`fbS_corner`), and the function is analytic on
  the polydisc of the radius `e^{κ/2} > 1`, `κ = δL^m/2^{14}` (`fbS_analytic_poly`).
* If the second end of `b` lies outside the set `Y` which contains `X⁺(ω)` for every walk with a nonzero coefficient,
  then `l_b(1_σ) = 0`: a term with a nonzero diagonal entry has the first end of `b` in `X(ω)` by (W1), and then the
  second end lies within `a_n` of it, in `X⁺(ω)` (`lb_zero_of_end`).
* The second end of the image bond is the image of the second end (`WGrid.bondEnd_lbMap`, `WGrid.bondEnd_mem_of`).
* `fbS_analytic_polyW`, `lb_zero_of_endW`: the same at a quadruple admissible on a set `W` which contains `X(ω)` for
  every walk with `X⁺(ω) ⊂ Y` (such as the core's `X⁻` of `lem:space-admissible`); the statements on `Y⁻` are their
  corollaries.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages WalkLocal LatticePaths SequenceIndex
  BlockFormDirichlet.LayerBump ParamWalks ParamExp JacReal JacZ

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Gen

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {m n : ℕ}
  (hmn : m + n ≤ S.mT + S.k)

omit [NeZero N] in
/-- `1_A(1_σ) = 1_σ` for `σ ⊂ A`. -/
lemma restrP_restr {ι : Type*} {A σ : Finset ι} (h : σ ⊆ A) :
    restrP A (restr σ fun _ => (1 : ℂ)) = restrP σ fun _ => 1 := by
  funext i
  simp only [restrP, restr]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (h h2) h1

/-- **The corner values of `t ↦ l_b(1_A t)`.** -/
lemma fbS_corner {Gg : GaugeGroup N} (hG : Gg.LieInput) {I : Type} (ω : I → RWalk hD RW)
    (K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (b : LBond S) {A σ : Finset (Pb hmn b)}
    (h : σ ⊆ A) (Φ : Quad S N) :
    fbS hG hmn ω K b A Φ (restr σ fun _ => 1) = lb hG hmn ω K b (extP hmn b (restrP σ fun _ => 1)) Φ := by
  unfold fbS
  congr 2
  funext i
  by_cases h2 : i ∈ σ
  · have h1 := h h2
    simp [restrP, restr, h1, h2]
  · by_cases h1 : i ∈ A <;> simp [restrP, restr, h1, h2]

/-- **`t ↦ l_b(1_σ t)` is analytic on the polydisc of the radius `e^{κ/2}`**, `κ = δL^m/2^{14}`, at a quadruple
admissible on a set `W` which contains `X(ω)` for every walk with `X⁺(ω) ⊂ Y`. -/
lemma fbS_analytic_polyW {Gg : GaugeGroup N} (hG : Gg.LieInput) (h4L : 4 < S.L)
    (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily Gg (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (hδ : 0 < δ) (b : LBond S)
    (σ : Finset (Pb hmn b)) {Y : Set (Tor (ellT S.L S.mT))} (hY : Ysig hmn b σ ⊆ Y)
    {W : Set (Site (SequenceAverages.N0 S))} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ W) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 W Φ) :
    ∀ p ∈ Poly (fun _ => Real.exp (δ * (S.L : ℝ) ^ m / 2 ^ 14 / 2)), AnalyticAt ℂ (fbS hG hmn ω K b σ Φ) p := by
  intro p hp
  have hL : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos (by exact_mod_cast S.Lpos) _
  have hκ : 0 < δ * (S.L : ℝ) ^ m / 2 ^ 14 := by positivity
  refine fbS_analyticAtW hG hmn h4L hMw hn hRM hK hδ b σ hκ.le (le_of_eq (by field_simp)) hY hW hΦ fun i => ?_
  exact lt_of_le_of_lt (hp i) (Real.exp_lt_exp.2 (by linarith))

/-- **`t ↦ l_b(1_σ t)` is analytic on the polydisc of the radius `e^{κ/2}`**, `κ = δL^m/2^{14}`. -/
lemma fbS_analytic_poly {Gg : GaugeGroup N} (hG : Gg.LieInput) (h4L : 4 < S.L)
    (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily Gg (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (hδ : 0 < δ) (b : LBond S)
    (σ : Finset (Pb hmn b)) {Y : Set (Tor (ellT S.L S.mT))} (hY : Ysig hmn b σ ⊆ Y) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' Y)) Φ) :
    ∀ p ∈ Poly (fun _ => Real.exp (δ * (S.L : ℝ) ^ m / 2 ^ 14 / 2)), AnalyticAt ℂ (fbS hG hmn ω K b σ Φ) p :=
  fbS_analytic_polyW hmn hG h4L hMw hn hRM hK hδ b σ hY (fun _ h => X_sub_Yminus h) hΦ

/-- The radius of the polydisc exceeds `1`. -/
lemma one_lt_poly_radius {δ : ℝ} (hδ : 0 < δ) : 1 < Real.exp (δ * (S.L : ℝ) ^ m / 2 ^ 14 / 2) := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos (by exact_mod_cast S.Lpos) _
  calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ < _ := Real.exp_lt_exp.2 (by positivity)

/-- The second end of a bond of the layer `n` lies within `a_n` of the first. -/
lemma bondEnd_mem_xplusF {b : LBond S} (hbn : b.1.1 = n) {Z : Set (Site (SequenceAverages.N0 S))}
    (h : initialFine S b ∈ Z) : WGrid.bondEnd S b ∈ xplusF (S.L ^ n) Z := by
  refine ⟨_, h, Pi.single b.1.2.2 ((S.L ^ b.1.1 : ℕ) : ℤ), fun i => ?_, rfl⟩
  by_cases hi : i = b.1.2.2
  · subst hi
    rw [Pi.single_eq_same, hbn, abs_of_nonneg (by positivity)]
  · rw [Pi.single_eq_of_ne hi, abs_zero]
    positivity

/-- **`l_b(1_σ)` vanishes if the second end of `b` lies outside the set `Y ⊃ Y(σ)`**, at a quadruple admissible on a
set `W` which contains `X(ω)` for every walk with `X⁺(ω) ⊂ Y`. -/
theorem lb_zero_of_endW {Gg : GaugeGroup N} (hG : Gg.LieInput) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily Gg (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (b : LBond S) (hbn : b.1.1 = n)
    (σ : Finset (Pb hmn b)) {Y : Set (Tor (ellT S.L S.mT))} (hY : Ysig hmn b σ ⊆ Y)
    {W : Set (Site (SequenceAverages.N0 S))} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ W) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 W Φ) (hend : S.ef (WGrid.bondEnd S b) ∉ Y) :
    lb hG hmn ω K b (extP hmn b (restrP σ fun _ => 1)) Φ = 0 := by
  have hterm : ∀ (Z : Mat) ι, (cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
      (extP hmn b (restrP σ fun _ => 1)) (ω ι) • K ι Φ (Pi.single (M := fun _ => Mat) b Z)) b = 0 := by
    intro Z ι
    rw [Pi.smul_apply]
    by_cases h0 : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
        (extP hmn b (restrP σ fun _ => 1)) (ω ι) = 0
    · rw [h0, zero_smul]
    · have hadm := hΦ.mono (X_sub_Ysig_W hmn b σ _ (ω ι) h0 hY hW)
      by_cases hin : initialFine S b ∈ (ω ι).X
      · exfalso
        apply hend
        exact hY (Xplus_sub_Ysig hmn b σ _ (ω ι) h0 (xplusF_sub_Xplus n (ω ι) (bondEnd_mem_xplusF hbn hin)))
      · rw [diag_zero hRM hK hadm _ hin, smul_zero]
  unfold lb
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : Lfun hmn ω K b (extP hmn b (restrP σ fun _ => 1)) Φ
      (Pi.single (M := fun _ => Mat) b ((basisC hG i : VC hG) : Mat)) b = 0 := by
    show (∑' ι, cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
      (extP hmn b (restrP σ fun _ => 1)) (ω ι) • K ι Φ
        (Pi.single (M := fun _ => Mat) b ((basisC hG i : VC hG) : Mat))) b = 0
    by_cases hs : Summable fun ι => cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
      (extP hmn b (restrP σ fun _ => 1)) (ω ι) • K ι Φ
        (Pi.single (M := fun _ => Mat) b ((basisC hG i : VC hG) : Mat))
    · rw [Pi.tsum_apply hs]
      rw [show (fun ι => _) = fun _ => (0 : Mat) from funext fun ι => hterm _ ι]
      exact tsum_zero
    · rw [tsum_eq_zero_of_not_summable hs]
      rfl
  rw [hz, map_zero, map_zero]

/-- **`l_b(1_σ)` vanishes if the second end of `b` lies outside the set `Y ⊃ Y(σ)`.** -/
theorem lb_zero_of_end {Gg : GaugeGroup N} (hG : Gg.LieInput) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily Gg (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (b : LBond S) (hbn : b.1.1 = n)
    (σ : Finset (Pb hmn b)) {Y : Set (Tor (ellT S.L S.mT))} (hY : Ysig hmn b σ ⊆ Y) {Φ : Quad S N}
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' Y)) Φ) (hend : S.ef (WGrid.bondEnd S b) ∉ Y) :
    lb hG hmn ω K b (extP hmn b (restrP σ fun _ => 1)) Φ = 0 :=
  lb_zero_of_endW hmn hG hRM hK b hbn σ hY (fun _ h => X_sub_Yminus h) hΦ hend

end Gen

namespace WGrid

variable (G : WGrid)

omit [NeZero N] in
/-- The first end of a bond whose cell lies in the polymer lies in `X`. -/
lemma init_mem {m : ℕ} {X : Finset (Tor (ellT G.T.L G.T.mT))}
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c) (b : LBond G.T) (hkb : kb m G.n b ∈ X) :
    initialFine G.T b ∈ G.X := by
  rw [hXX]
  exact Set.mem_iUnion₂.2 ⟨_, hkb, (kb_spec (S := G.T) m G.n b).2⟩

omit [NeZero N] in
lemma single_small (μ : Fin 4) (i : Fin 4) :
    2 * |(Pi.single μ ((G.S.L ^ G.n : ℕ) : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) := by
  have h := G.Lpow_n_lt
  by_cases hi : i = μ
  · subst hi
    rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]
    exact h
  · rw [Pi.single_eq_of_ne hi, abs_zero, mul_zero]
    have : (0 : ℤ) ≤ ((G.S.L ^ G.n : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith

omit [NeZero N] in
lemma single_small' (μ : Fin 4) (i : Fin 4) :
    2 * |(Pi.single μ ((G.S.L ^ G.n : ℕ) : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := by
  have h := G.Lpow_n_lt'
  by_cases hi : i = μ
  · subst hi
    rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]
    exact h
  · rw [Pi.single_eq_of_ne hi, abs_zero, mul_zero]
    have : (0 : ℤ) ≤ ((G.S.L ^ G.n : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith

omit [NeZero N] in
/-- The second end of a bond of the layer `n`, as a shift of the first. -/
lemma bondEnd_eq (hO : G.InRegion) (b : LBond G.T) (hb : initialFine G.T b ∈ G.X) :
    WGrid.bondEnd G.T b = ofs (initialFine G.T b) (Pi.single b.1.2.2 ((G.S.L ^ G.n : ℕ) : ℤ)) := by
  unfold WGrid.bondEnd
  rw [G.lbond_scale hO b hb]
  rfl

omit [NeZero N] in
lemma bondEnd_eq' (b' : LBond G.T') (hsc : b'.1.1 = G.n) :
    WGrid.bondEnd G.T' b' = ofs (initialFine G.T' b') (Pi.single b'.1.2.2 ((G.S.L ^ G.n : ℕ) : ℤ)) := by
  have e : G.T'.L ^ G.n = G.S.L ^ G.n := by rw [show G.T'.L = G.S.L from G.hL]
  unfold WGrid.bondEnd
  rw [hsc, e]

omit [NeZero N] in
/-- **The second end of the image bond is the image of the second end.** -/
lemma bondEnd_lbMap (hO : G.InRegion) (b : LBond G.T) (hb : initialFine G.T b ∈ G.X)
    (hend : WGrid.bondEnd G.T b ∈ G.X) :
    WGrid.bondEnd G.T' (G.lbMap b hb) = G.τ.map (WGrid.bondEnd G.T b) := by
  rw [G.bondEnd_eq' _ (G.lbond_scale hO b hb), G.initialFine_lbMap, G.bondEnd_eq hO b hb]
  rw [G.bondEnd_eq hO b hb] at hend
  exact ((G.τ.map_ofs hb hend (G.single_small _) (G.single_small' _)).trans
    (congrArg (ofs _) (single_comp_symm G.τ.σ _ _))).symm

omit [NeZero N] in
/-- **A site of `X` whose image is the second end of the image bond is the second end.** -/
lemma bondEnd_of_map (hO : G.InRegion) (b : LBond G.T) (hb : initialFine G.T b ∈ G.X)
    {y : Site (SequenceAverages.N0 G.T)}
    (hy : y ∈ G.X) (he : WGrid.bondEnd G.T' (G.lbMap b hb) = G.τ.map y) : WGrid.bondEnd G.T b = y := by
  rw [G.bondEnd_eq' _ (G.lbond_scale hO b hb), G.initialFine_lbMap] at he
  have e1 : (fun i => (y i - initialFine G.T b i).valMinAbs) = Pi.single b.1.2.2 ((G.S.L ^ G.n : ℕ) : ℤ) := by
    funext i
    rw [← G.τ.valMinAbs_sub hy hb i, ← he, vma_ofs_sub _ _ (G.single_small' _) (G.τ.σ i)]
    show (Pi.single (G.τ.σ b.1.2.2) ((G.S.L ^ G.n : ℕ) : ℤ) : Fin 4 → ℤ) (G.τ.σ i) = _
    rw [← single_comp_symm, Function.comp_apply, Equiv.symm_apply_apply]
  rw [G.bondEnd_eq hO b hb, ← e1]
  exact (ofs_vma _ y).symm

omit [NeZero N] in
/-- `cellMap` is injective on the cells of the polymer. -/
lemma cellMap_injOn {m : ℕ} {X : Finset (Tor (ellT G.T.L G.T.mT))}
    (hXL : ∀ c ∈ X, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m G.n))
    (hXX : G.X = G.T.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := G.T) m G.n) c) : Set.InjOn G.cellMap ↑X := by
  intro c₁ h₁ c₂ h₂ he
  have h1 := G.τ.injOn (G.crd_mem hXL hXX h₁) (G.crd_mem hXL hXX h₂) (ef_inj he)
  rw [← latPt_spec G.T (hXL c₁ h₁), h1, latPt_spec G.T (hXL c₂ h₂)]

end WGrid

end GridMaps
end CoreLean
