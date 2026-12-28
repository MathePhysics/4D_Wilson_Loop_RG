module

public import CoreLean.DataKindBlockNorm
public import CoreLean.DetDefs
public import CoreLean.KindSeminorm
public import CoreLean.JacF

@[expose] public section

/-!
# `lem:determinant-polymers`: the diagonal entry of `𝓛_b(s)`

For parameters `s = t1_σ` which vanish outside `σ ⊆ σ₀(b)`, with `|t| ≤ e^{κ₁'}`:

* a term with `s_ι ≠ 0` has its cells of `σ₀(b)` which meet `X⁺(ω(ι))` in `σ` (`cellsP_sub`), so that
  `X⁺(ω(ι)) ⊆ Y(σ) = k_b ∪ ⋃σ` (`Xplus_sub_Ysig`) and `X(ω(ι))` lies in `Y(σ)⁻` (`X_sub_Ysig_minus`);
* `|s_ι| ≤ e^{16κ₁'}e^{δd_ω(y, y')/2}` (`coef_bound`, `lem:parameter-walks` for these parameters);
* at a quadruple admissible on `Y⁻` for a set `Y ⊇ Y(σ)`, the map `Z ↦ (𝓛_b(s)(Z1_b))(b)` is a linear map `T` of the
  matrices, it maps `𝔤^c` to itself when the terms map data with values in `𝔤^c` to such data, and
  `‖T‖ ≤ e^{16κ₁'}N_𝒟C`, by the block bound of `lem:walk-expansion-parameters`(i) at `y = y' = b₋`, the block norm of
  `Z1_b` being `‖Z‖` at the first end of `b` and `0` elsewhere (`entry_clm`); hence
  `|l_b(s)| ≤ dim 𝔤 e^{16κ₁'}N_𝒟C` (`norm_lb_le`).
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp JacLog JacF

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

/-- **`Y(σ)`**: the cell `k_b` and the cells of `σ`. -/
def Ysig (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) : Set Torus :=
  cell (piSide (S := S) m n) (kb m n b) ∪ ⋃ c ∈ σ, cell (piSide (S := S) m n) c.1

omit [NeZero N] in
/-- The cells of `σ₀(b)` which meet `X⁺(ω)` of a term with a nonvanishing parameter `s = t1_σ` lie in `σ`. -/
lemma cellsP_sub (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) (ω₀ : RWalk hD RW)
    (h : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) ω₀ ≠ 0)
    {c : Torus} (hc : c ∈ cellsP hmn (cell (piSide (S := S) m n) (kb m n b)) ω₀) :
    ∃ hc0 : c ∈ sig0 hmn b, (⟨c, hc0⟩ : Pb hmn b) ∈ σ := by
  have hne := cellParam_ne_zero h hc
  have hmem := (mem_cellsP.1 hc).1
  rw [paramCubes_eq hmn b] at hmem
  have hc0 : c ∈ sig0 hmn b := by
    rw [sig0, Finset.mem_erase, Set.Finite.mem_toFinset]
    exact ⟨hmem.2, hmem.1⟩
  refine ⟨hc0, ?_⟩
  by_contra hσ
  apply hne
  simp [extP, hc0, restrP, hσ]

omit [NeZero N] in
/-- **`X⁺(ω) ⊆ Y(σ)`** for a term with a nonvanishing parameter. -/
lemma Xplus_sub_Ysig (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) (ω₀ : RWalk hD RW)
    (h : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) ω₀ ≠ 0) :
    Xplus n ω₀ ⊆ Ysig hmn b σ := by
  have hsub := Xplus_sub_YSigma hmn (σ := σ.map ⟨Subtype.val, Subtype.val_injective⟩) (piSide_pos m n) ω₀
    fun c hc => by
      obtain ⟨hc0, hσ⟩ := cellsP_sub hmn b σ t ω₀ h hc
      exact Finset.mem_map.2 ⟨⟨c, hc0⟩, hσ, rfl⟩
  refine hsub.trans ?_
  rintro y (hy | hy)
  · exact Or.inl hy
  · obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨c', hc', rfl⟩ := Finset.mem_map.1 hc
    exact Or.inr (Set.mem_iUnion₂.2 ⟨c', hc', hyc⟩)

omit [NeZero N] in
lemma Yminus_mono {Y Y' : Set Fine} (h : Y ⊆ Y') : Yminus (S := S) Y ⊆ Yminus Y' := fun _ hx =>
  ⟨h hx.1, fun z hz => hx.2 z fun hzY => hz (h hzY)⟩

omit [NeZero N] in
/-- **`X(ω) ⊆ Y⁻`** for a term with a nonvanishing parameter and a set `Y ⊇ Y(σ)`. -/
lemma X_sub_Ysig_minus (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) (ω₀ : RWalk hD RW)
    (h : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) ω₀ ≠ 0)
    {Y : Set Torus} (hY : Ysig hmn b σ ⊆ Y) : ω₀.X ⊆ Yminus (S := S) (S.ef ⁻¹' Y) :=
  (X_sub_Yminus (Xplus_sub_Ysig hmn b σ t ω₀ h)).trans (Yminus_mono fun _ hx => hY hx)

omit [NeZero N] in
/-- **`X(ω) ⊆ W`** for a term with a nonvanishing parameter, a set `Y ⊇ Y(σ)`, and a set `W` of sites which contains
the sets `X(ω₀)` of the walks with `X⁺(ω₀) ⊆ Y`. The sets `Y⁻` (`X_sub_Yminus`) and the core's `X⁻` of the points at
the distance at least `a₀` from the complement of `Y` in the torus are such sets. -/
lemma X_sub_Ysig_W (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) (ω₀ : RWalk hD RW)
    (h : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) ω₀ ≠ 0)
    {Y : Set Torus} (hY : Ysig hmn b σ ⊆ Y) {W : Set Fine} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ W) :
    ω₀.X ⊆ W :=
  hW ω₀ ((Xplus_sub_Ysig hmn b σ t ω₀ h).trans hY)

omit [NeZero N] in
/-- **The parameters `s = t1_σ` are bounded** by `e^{κ₁'}` on the cells of `σ₀(b)`. -/
lemma extP_le (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) {κp : ℝ}
    (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) (c : Torus) : ‖extP hmn b (restrP σ t) c‖ ≤ Real.exp κp := by
  unfold extP restrP
  split_ifs
  · exact ht _
  · rw [norm_zero]; exact (Real.exp_pos _).le
  · rw [norm_zero]; exact (Real.exp_pos _).le

/-- **`lem:parameter-walks` for `s = t1_σ`.** -/
lemma coef_bound (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) {κp δ : ℝ} (hκ : 0 ≤ κp) (hδ : 0 < δ)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) (ω₀ : RWalk hD RW) (y y' : Fine) :
    ‖cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) ω₀‖ ≤
      Real.exp (16 * κp) * Real.exp (δ / 2 * ω₀.dist y y') :=
  paramP_walks hD h4L hMw hn hmn _ _ hκ hδ hδM (fun c _ => extP_le hmn b σ t ht c) ω₀ y y'

/-- The block norm of the data `Z1_b`: `‖Z‖` at the first end of `b`, `0` elsewhere. -/
lemma blk_single_le (U : Config N (SequenceAverages.N0 S)) (b : SequenceIndex.LBond S) (Z : Mat) (y : Bp S) :
    (dataKind (N := N) S).blk U (Pi.single (M := fun _ => Mat) b Z) y ≤
      if y = layerInitialCenter b then ‖Z‖ else 0 := by
  refine dataKind_blk_le S U _ y (fun c hc => ?_) (by split_ifs <;> simp)
  by_cases hcb : c = b
  · subst hcb
    simp only [hc.symm, ↓reduceIte, Pi.single_eq_same, le_refl]
  · rw [Pi.single_eq_of_ne hcb, norm_zero]
    split_ifs <;> simp

include hG in
/-- **The diagonal entry of `𝓛_b(t1_σ)` as a linear map of the matrices** (see the module documentation), at a
quadruple admissible on a set `W` which contains the sets `X(ω₀)` of the walks with `X⁺(ω₀) ⊆ Y`. -/
theorem entry_clmW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC)
    (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) {Y : Set Torus}
    (hY : Ysig hmn b σ ⊆ Y) {W : Set Fine} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ W) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 W Φ) :
    ∃ T : Mat →L[ℂ] Mat, (∀ Z, Lfun hmn ω K b (extP hmn b (restrP σ t)) Φ (Pi.single (M := fun _ => Mat) b Z) b = T Z) ∧
      (∀ X ∈ G.lieC, T X ∈ G.lieC) ∧ ‖T‖ ≤ Real.exp (16 * κp) * countND RW * C := by
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dks := dataKind_isSeminormKind (N := N) (S := S)
  set cf : I → ℂ := fun ι =>
    cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) (ω ι) with hcf
  have hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y') := fun ι y y' =>
    coef_bound hmn h4L hMw hn b σ t hκ hδ hδM ht (ω ι) y y'
  have hadm : ∀ ι, cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ := fun ι h =>
    hΦ.mono (X_sub_Ysig_W hmn b σ t (ω ι) h hY hW)
  obtain ⟨hsum, hbb⟩ := cparam_block_bound_on hsep hK dk dk dks dks hδ hpw hadm (X := Set.univ)
    (fun _ _ => Set.subset_univ _) (fun _ _ => Set.subset_univ _)
  have hB := majorant_nonneg hK
  have hL : ∀ f, Lfun hmn ω K b (extP hmn b (restrP σ t)) Φ f = ∑' ι, cf ι • K ι Φ f := fun f => rfl
  -- the linear map
  let Lm : Mat →ₗ[ℂ] Mat :=
    { toFun := fun Z => (∑' ι, cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b Z)) b
      map_add' := fun Z W => by
        have e : ∀ ι, cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b (Z + W)) =
            cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b Z) + cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b W) :=
          fun ι => by rw [Pi.single_add, map_add, smul_add]
        simp only [e]
        rw [(hsum _).tsum_add (hsum _), Pi.add_apply]
      map_smul' := fun c Z => by
        have e : ∀ ι, cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b (c • Z)) =
            c • (cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b Z)) :=
          fun ι => by rw [Pi.single_smul, map_smul, smul_comm]
        simp only [e]
        rw [(hsum _).tsum_const_smul c, Pi.smul_apply, RingHom.id_apply] }
  refine ⟨LinearMap.toContinuousLinearMap Lm, fun Z => rfl, fun X hX => ?_, ?_⟩
  · -- `𝔤^c` is mapped to itself
    show (∑' ι, cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b X)) b ∈ G.lieC
    have hf : ∀ c, Pi.single (M := fun _ => Mat) b X c ∈ G.lieC := fun c => by
      by_cases hc : c = b
      · subst hc; rw [Pi.single_eq_same]; exact hX
      · rw [Pi.single_eq_of_ne hc]; exact G.lie_subset_lieC G.zero_mem_lie
    have hclosed : IsClosed ((G.lieCSubmodule hG : Set Mat)) := Submodule.isClosed_of_finiteDimensional _
    have hs := ((hsum (Pi.single (M := fun _ => Mat) b X)).hasSum).mapL
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceIndex.LBond S => Mat) b)
    rw [← GaugeGroup.mem_lieCSubmodule hG]
    refine hclosed.mem_of_tendsto hs (Filter.Eventually.of_forall fun u => ?_)
    refine (G.lieCSubmodule hG).sum_mem fun ι _ => ?_
    show (cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b X)) b ∈ G.lieCSubmodule hG
    rw [Pi.smul_apply]
    exact (G.lieCSubmodule hG).smul_mem _ ((GaugeGroup.mem_lieCSubmodule hG).2 (hKlie ι Φ _ hf b))
  · -- the bound
    refine ContinuousLinearMap.opNorm_le_bound _ (by unfold countND; positivity) fun Z => ?_
    show ‖(∑' ι, cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b Z)) b‖ ≤ _
    have h1 := le_dataKind_blk (N := N) S Φ.U (∑' ι, cf ι • K ι Φ (Pi.single (M := fun _ => Mat) b Z))
      (c := b) rfl
    have h2 := hbb.2.2 (Pi.single (M := fun _ => Mat) b Z) (layerInitialCenter b) (Set.mem_univ _)
    refine h1.trans (h2.trans ?_)
    rw [zpow_zero, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold countND; positivity)
    refine (Finset.sum_le_univ_sum_of_nonneg fun y' =>
      mul_nonneg (Real.exp_pos _).le (dataKind_blk_nonneg S _ _ _)).trans ?_
    calc ∑ y' : Bp S, Real.exp (-(δ / 2 * S.dF (layerInitialCenter b).1 y'.1)) *
            (dataKind (N := N) S).blk Φ.U (Pi.single (M := fun _ => Mat) b Z) y'
        ≤ ∑ y' : Bp S, Real.exp (-(δ / 2 * S.dF (layerInitialCenter b).1 y'.1)) *
            (if y' = layerInitialCenter b then ‖Z‖ else 0) :=
          Finset.sum_le_sum fun y' _ =>
            mul_le_mul_of_nonneg_left (blk_single_le Φ.U b Z y') (Real.exp_pos _).le
      _ = ‖Z‖ := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S.dF_self, mul_zero,
            neg_zero, Real.exp_zero, one_mul]

include hG in
/-- **The diagonal entry of `𝓛_b(t1_σ)` as a linear map of the matrices** (see the module documentation), at a
quadruple admissible on `Y⁻`. -/
theorem entry_clm (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC)
    (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) {Y : Set Torus}
    (hY : Ysig hmn b σ ⊆ Y) {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' Y)) Φ) :
    ∃ T : Mat →L[ℂ] Mat, (∀ Z, Lfun hmn ω K b (extP hmn b (restrP σ t)) Φ (Pi.single (M := fun _ => Mat) b Z) b = T Z) ∧
      (∀ X ∈ G.lieC, T X ∈ G.lieC) ∧ ‖T‖ ≤ Real.exp (16 * κp) * countND RW * C :=
  entry_clmW hG hmn h4L hMw hn hsep hRM hK hδ hKlie b σ t hκ hδM ht hY (fun _ h => X_sub_Yminus h) hΦ

include hG in
/-- **`|l_b(t1_σ)| ≤ dim 𝔤 e^{16κ₁'}N_𝒟C`**: the trace of a map of `𝔤^c` is at most its dimension times its norm;
at a quadruple admissible on a set `W` which contains the sets `X(ω₀)` of the walks with `X⁺(ω₀) ⊆ Y`. -/
theorem norm_lb_leW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC)
    (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) {Y : Set Torus}
    (hY : Ysig hmn b σ ⊆ Y) {W : Set Fine} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ W) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 W Φ) :
    ‖lb hG hmn ω K b (extP hmn b (restrP σ t)) Φ‖ ≤
      (Module.finrank ℝ (VR hG) : ℝ) * (Real.exp (16 * κp) * countND RW * C) := by
  obtain ⟨T, hT, hTl, hTn⟩ :=
    entry_clmW hG hmn h4L hMw hn hsep hRM hK hδ hKlie b σ t hκ hδM ht hY hW hΦ
  rw [lb_eq_trace hG hmn ω K b _ Φ T hT hTl]
  have h := norm_trL_le (restrC hG T hTl)
  rw [trL_apply, finrank_VC] at h
  exact h.trans (mul_le_mul_of_nonneg_left ((norm_restrC_le hG T hTl).trans hTn) (Nat.cast_nonneg _))

include hG in
/-- **`|l_b(t1_σ)| ≤ dim 𝔤 e^{16κ₁'}N_𝒟C`**, at a quadruple admissible on `Y⁻`. -/
theorem norm_lb_le (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC)
    (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) {Y : Set Torus}
    (hY : Ysig hmn b σ ⊆ Y) {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' Y)) Φ) :
    ‖lb hG hmn ω K b (extP hmn b (restrP σ t)) Φ‖ ≤
      (Module.finrank ℝ (VR hG) : ℝ) * (Real.exp (16 * κp) * countND RW * C) :=
  norm_lb_leW hG hmn h4L hMw hn hsep hRM hK hδ hKlie b σ t hκ hδM ht hY (fun _ h => X_sub_Yminus h) hΦ

end WalkFamilies

end CoreLean
