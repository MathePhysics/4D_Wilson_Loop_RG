module

public import CoreLean.PairSymmetry
public import CoreLean.FieldBoundsCongr
public import CoreLean.StepActLAGeo
public import CoreLean.LAGridExtend
public import CoreLean.WilsonLoop.Core.CubesGrid
public import CoreLean.WilsonLoop.Core.PairClass

@[expose] public section

/-!
# The Classes of Pairs under a Grid Map between Two Tori

A grid map `τ` of a set of sites of one torus into a second torus carries the pairs on a domain `X` to the pairs on the domain `X'` whose sites are the images of
the sites of `X`. The second entries of the pairs are compared at the interior bonds only, since the classes do not read the others. A field of a move on `X'` is
pulled back to `X`, a domain in `X'` is the image of a domain in `X`; so the classes of the recursion `pairClass` on the two tori are carried, if the sets `𝒟_m` are.

## Main Statements

* `SameScales`: the two tori have the same scales, and both are large; `PairsMatch`: two pairs with gauge fields correspond.
* `current_map`: the current at an interior bond; `PairsMatch.moved`: **the moved pairs correspond**, for the pullback of the field of the move.
* `exists_domain_map`: a domain in the image of a union of cubes is the image of a domain.
* `CarriedBy`, `CarriedBy.moveArgs`, `carriedBy_pairClass`: **the classes of the recursion are carried**.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies WalkLocal GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The two tori have the same scales**, and both are large against the cubes of the scale `n`. -/
structure SameScales (S S' : SeqDom) (n : ℕ) : Prop where
  k_eq : S'.k = S.k
  L_eq : S'.L = S.L
  mM_eq : S'.mM = S.mM
  lt_k : n + 1 ≤ S.k
  wide : 10 * S.L ^ S.mM < S.L ^ S.mT
  wide' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT
  large : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S
  large' : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S'

variable {S S' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 S))}

namespace SameScales

variable (h : SameScales S S' n)
include h

theorem twelve : 12 < SequenceAverages.N0 S ∧ 12 < SequenceAverages.N0 S' := by
  have h1 := Nat.one_le_pow n S.L S.Lpos
  have h2 := h.large
  have h3 := h.large'
  omega

theorem large_of_le {j : ℕ} (hj : j ≤ n) : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S ∧ 4 * (S.L ^ j + 2) < SequenceAverages.N0 S' := by
  have h1 := Nat.pow_le_pow_right S.Lpos hj
  have h2 := h.large
  have h3 := h.large'
  omega

theorem a0_eq : SequenceAverages.a0 S' = SequenceAverages.a0 S := by
  unfold SequenceAverages.a0
  rw [h.L_eq, h.k_eq]

theorem aC_eq : aC S' = aC S := congrArg Complex.ofReal h.a0_eq

end SameScales

/-! ### The current -/

section Current

variable (τ : GridMap S S' n X₀)

omit [NeZero N] in
/-- **Supported configurations with the same values at corresponding bonds agree on the boxes** about a site and its image. -/
theorem agreeP_supported {W : Set (Site (SequenceAverages.N0 S))} (hW : W ⊆ X₀) (U : SupportedConfig S W N) (U' : SupportedConfig S' (τ.map '' W) N)
    (hUU : ∀ μ x, x ∈ bondsOf W μ → supportedConfigValue S' (τ.map '' W) U' (τ.σ μ) (τ.map x) = supportedConfigValue S W U μ x)
    {x₀ : Site (SequenceAverages.N0 S)} (hx₀ : x₀ ∈ X₀) {r : ℕ} (hr : 2 * (r + 1) < SequenceAverages.N0 S) (hr' : 2 * (r + 1) < SequenceAverages.N0 S') :
    AgreeP τ.σ (supportedConfigValue S W U) (supportedConfigValue S' (τ.map '' W) U') x₀ (τ.map x₀) r := by
  intro v hv μ
  have hv1 : ∀ i, |v i| ≤ ((r + 1 : ℕ) : ℤ) := fun i => (hv i).trans (by push_cast; exact (lt_add_one _).le)
  have hve : ∀ i, |((v + Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) i| ≤ ((r + 1 : ℕ) : ℤ) := fun i => by
    have h1 := hv i
    have h2 := abs_single_le_one μ i (c := 1) (by norm_num)
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by push_cast; linarith only [h1, h2])
  have hsm : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((r + 1 : ℕ) : ℤ)) → (∀ i, 2 * |w i| < (SequenceAverages.N0 S : ℤ)) ∧ ∀ i, 2 * |w i| < (SequenceAverages.N0 S' : ℤ) :=
    fun w hw => ⟨fun i => by have := hw i; omega, fun i => by have := hw i; omega⟩
  obtain ⟨hs1, hs1'⟩ := hsm v hv1
  obtain ⟨hs2, hs2'⟩ := hsm _ hve
  have hend : ofs x₀ (v + Pi.single μ 1) = ofs x₀ v + unit _ μ := by rw [ofs_add_single, one_smul]
  have hend' : ofs (τ.map x₀) ((v + Pi.single μ (1 : ℤ)) ∘ τ.σ.symm) = ofs (τ.map x₀) (v ∘ τ.σ.symm) + unit _ (τ.σ μ) := by
    rw [show (v + Pi.single μ (1 : ℤ)) ∘ τ.σ.symm = v ∘ τ.σ.symm + Pi.single (τ.σ μ) 1 from congrArg (v ∘ τ.σ.symm + ·) (single_comp_symm τ.σ μ 1),
      ofs_add_single, one_smul]
  have hb : ofs (τ.map x₀) (v ∘ τ.σ.symm) ∈ bondsOf (τ.map '' W) (τ.σ μ) ↔ ofs x₀ v ∈ bondsOf W μ := by
    refine and_congr (τ.ofs_mem_image_iff hW hx₀ hs1 hs1') ?_
    rw [← hend, ← hend']
    exact τ.ofs_mem_image_iff hW hx₀ hs2 hs2'
  by_cases h : ofs x₀ v ∈ bondsOf W μ
  · rw [← τ.map_ofs hx₀ (hW h.1) hs1 hs1']
    exact hUU μ _ h
  · have e1 : supportedConfigValue S W U μ (ofs x₀ v) = 1 := by
      unfold supportedConfigValue; exact dite_eq_right h
    have e2 : supportedConfigValue S' (τ.map '' W) U' (τ.σ μ) (ofs (τ.map x₀) (v ∘ τ.σ.symm)) = 1 := by
      unfold supportedConfigValue; exact dite_eq_right fun h' => h (hb.1 h')
    rw [e1, e2]

variable {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))}

/-- **The current at an interior bond** is carried, for configurations with the same values at the corresponding bonds of the set. -/
theorem current_map (hG : G.LieInput) (hs : SameScales S S' n) (hW : fineSet S X ⊆ X₀) (hWW : τ.map '' fineSet S X = fineSet S' X')
    {U : Config N (SequenceAverages.N0 S)} {U' : Config N (SequenceAverages.N0 S')}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U' (τ.σ μ) (τ.map x) = U μ x) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : IsInteriorBond S (fineSet S X) μ x) :
    current (aC S') hG U' (τ.σ μ) (τ.map x) = current (aC S) hG U μ x := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  have hxX := hW hx.1.1
  have hN : 7 ≤ SequenceAverages.N0 S := by omega
  have hN' : 7 ≤ SequenceAverages.N0 S' := by omega
  have hx' : IsInteriorBond S' (τ.map '' fineSet S X) (τ.σ μ) (τ.map x) := (interior_mapW_iff τ hN hN' hW hxX μ).2 hx
  have e : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y = supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U) ν y := fun ν y hy =>
    (configValue_on S (restrictSupport S (fineSet S X) U) hy).symm
  have e' : ∀ ν, ∀ y ∈ bondsOf (τ.map '' fineSet S X) ν, U' ν y = supportedConfigValue S' (τ.map '' fineSet S X) (restrictSupport S' (τ.map '' fineSet S X) U') ν y := fun ν y hy =>
    (configValue_on S' (restrictSupport S' (τ.map '' fineSet S X) U') hy).symm
  rw [current_congr_interior hG e hx, current_congr_interior hG e' hx', hs.aC_eq]
  refine current_agreeP hG _ (agreeP_supported τ hW _ _ (fun ν y hy => ?_) hxX (by omega) (by omega)) μ
  rw [← e ν y hy, ← e' _ _ ((bondsOf_mapW_iff τ hN hN' hW (hW hy.1) ν).2 hy)]
  exact hU ν y hy

end Current

/-! ### The pairs -/

/-- **Two pairs with gauge fields correspond**: the configurations at the bonds of the set, the second entries at the interior bonds. -/
structure PairsMatch (τ : GridMap S S' n X₀) {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))}
    (p : RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)
    (p' : RetainedSmallField.PairOn (N := N) S' X' × SupportedConfig S' (fineSet S' X') N) : Prop where
  cfg : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, pairConfig S' p'.1 (τ.σ μ) (τ.map x) = pairConfig S p.1 μ x
  form : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → formValue S' X' p'.1.2 (τ.σ μ) (τ.map x) = formValue S X p.1.2 μ x
  real : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, supportedConfigValue S' (fineSet S' X') p'.2 (τ.σ μ) (τ.map x) = supportedConfigValue S (fineSet S X) p.2 μ x

/-- The pullback of a form, cut to the bonds of `X`. -/
def pullForm (τ : GridMap S S' n X₀) (X : Set (Tor (ellT S.L S.mT))) (A' : Form1 N (SequenceAverages.N0 S')) : Form1 N (SequenceAverages.N0 S) := fun μ x =>
  if x ∈ bondsOf (fineSet S X) μ then A' (τ.σ μ) (τ.map x) else 0

section Move

variable (τ : GridMap S S' n X₀) {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))} (hs : SameScales S S' n)
  (hW : fineSet S X ⊆ X₀) (hWW : τ.map '' fineSet S X = fineSet S' X')

include hs hW hWW in
/-- The bonds of the image. -/
theorem bond_map_iff {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X₀) : τ.map x ∈ bondsOf (fineSet S' X') (τ.σ μ) ↔ x ∈ bondsOf (fineSet S X) μ := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  rw [← hWW]
  exact bondsOf_mapW_iff τ (by omega) (by omega) hW hx μ

include hs hW hWW in
theorem interior_map_iff {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X₀) :
    IsInteriorBond S' (fineSet S' X') (τ.σ μ) (τ.map x) ↔ IsInteriorBond S (fineSet S X) μ x := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  rw [← hWW]
  exact interior_mapW_iff τ (by omega) (by omega) hW hx μ

include hs hW hWW in
/-- **The bounds of a form on `X'` are the bounds of its pullback on `X`**, at the scale `j`, for unions of cubes of the scale `l`. -/
theorem fieldBounds_pull {j l : ℕ} (hj : j ≤ n) (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) l) X) (hX' : IsCubeUnion S' (gridSide S' (S'.L ^ S'.mM) l) X') {U : Config N (SequenceAverages.N0 S)} {U' : Config N (SequenceAverages.N0 S')}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U' (τ.σ μ) (τ.map x) = U μ x) {β b : ℝ} {A' : Form1 N (SequenceAverages.N0 S')}
    (hF : FieldBounds S' X' j U' β b A') : FieldBounds S X j U β b (pullForm τ X A') := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  obtain ⟨hNj, hNj'⟩ := hs.large_of_le hj
  have hN : 7 ≤ SequenceAverages.N0 S := by omega
  have hN' : 7 ≤ SequenceAverages.N0 S' := by omega
  have hsp : sp S'.L S'.k j = sp S.L S.k j := by rw [hs.L_eq, hs.k_eq]
  -- the form on the second torus is cut to the bonds of `X'`
  set B' : Form1 N (SequenceAverages.N0 S') := fun μ y => if y ∈ bondsOf (fineSet S' X') μ then A' μ y else 0 with hB'
  have hF' : FieldBounds S' X' j U' β b B' := hF.congr (by rw [hs.L_eq]; omega) fun μ y hy => (ite_eq_left hy).symm
  have hA : ∀ ν x, x ∈ X₀ → B' (τ.σ ν) (τ.map x) = pullForm τ X A' ν x := fun ν x hx => by
    show (if _ then _ else _) = if _ then _ else _
    exact ite_congr (propext (bond_map_iff τ hs hW hWW hx)) (fun _ => rfl) fun _ => rfl
  have e1 := sup1On_map τ hN hN' hW hWW (A := pullForm τ X A') (A' := B') fun μ y hy => hA μ y (hW hy.1)
  have e2 := supGradOn_map τ hN hN' hW hWW hs.aC_eq (fun μ y hy => hU μ y hy) (A := pullForm τ X A') (A' := B') fun ν y hy => hA ν y (hW hy)
  have e3 : holderGradOn S' X' j U' β B' = holderGradOn S X j U β (pullForm τ X A') := by
    have hg : ∀ (q : Fin 4 × Fin 4) x, x ∈ fineSet S X →
        Transports.gradU (aC S') U' B' (Equiv.prodCongr τ.σ τ.σ q) (τ.map x) = Transports.gradU (aC S) U (pullForm τ X A') q x := fun q x hx => by
      show (aC S')⁻¹ • (Ad (U' (τ.σ q.1) (τ.map x)) (B' (τ.σ q.2) (τ.map x + CoreLean.unit _ (τ.σ q.1))) - B' (τ.σ q.2) (τ.map x)) =
        (aC S)⁻¹ • (Ad (U q.1 x) (pullForm τ X A' q.2 (x + CoreLean.unit _ q.1)) - pullForm τ X A' q.2 x)
      rw [hA q.2 x (hW hx), hs.aC_eq]
      by_cases hn : x + CoreLean.unit _ q.1 ∈ fineSet S X
      · rw [← τ.map_add_unit (by omega) (by omega) q.1 (hW hx) (hW hn), hA q.2 _ (hW hn), hU q.1 x ⟨hx, hn⟩]
      · have h1 : pullForm τ X A' q.2 (x + CoreLean.unit _ q.1) = 0 := ite_eq_right fun h => hn h.1
        have h2 : B' (τ.σ q.2) (τ.map x + CoreLean.unit _ (τ.σ q.1)) = 0 :=
          ite_eq_right fun h => hn ((bond_map_iff τ hs hW hWW (hW hx)).1 ⟨hWW.subset (mem_image_of_mem _ hx), h.1⟩).2
        rw [h1, h2]
        simp only [Ad, mul_zero, zero_mul]
    obtain ⟨C, hC, hCe⟩ := RetainedUnit.cubes_odd hX rfl
    obtain ⟨C', hC', hCe'⟩ := RetainedUnit.cubes_odd hX' (H := Blocks.half S.L (S.mM + l)) (by rw [hs.L_eq, hs.mM_eq])
    have ht : ∀ {T : SeqDom} {Y : Set (Tor (ellT T.L T.mT))}, (fun (q : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 T)) =>
        pairBox T (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y) =
        fun q x x' => True ∧ pairBox T (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y := fun {T Y} => by funext q x x'; simp
    unfold holderGradOn
    rw [ht, ht]
    clear_value B'
    subst hCe hCe'
    exact holderOn_map τ (le_trans (by norm_num) hN) (le_trans (by norm_num) hN') hs.L_eq hC hC' hW hWW
      (fun q : Fin 4 × Fin 4 => squareOffsets q.1 q.2) (fun q => squareOffsets_nonempty q.1 q.2) (fun q => by simp [squareOffsets])
      (fun q => squareOffsets_range q.1 q.2) (fun _ => True) (Equiv.prodCongr τ.σ τ.σ) (fun _ => Iff.rfl)
      (fun q ν => offsets_perm τ.σ (squareOffsets_perm τ.σ q.1 q.2) _ _ ν) j hNj hNj' (fun μ y h1 h2 => hU μ y ⟨h1, h2⟩) β _ _ hg
  exact ⟨by rw [← e1, ← hsp]; exact hF'.sup, by rw [← e2, ← hsp]; exact hF'.grad, by rw [← e3, ← hsp]; exact hF'.holder⟩

include hs hW hWW in
/-- **The field of a move on `X'` is pulled back** to a field of a move on `X`. -/
theorem isMoveField_pull {hG : G.LieInput} {Q : PairSetting hG S} {Q' : PairSetting hG S'} (hβ : Q'.βd = Q.βd) {j : ℕ} (hj : j ≤ n) (hX : IsLocDomain S j X)
    (hX' : IsLocDomain S' j X') {U : Config N (SequenceAverages.N0 S)} {U' : Config N (SequenceAverages.N0 S')}
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U' (τ.σ μ) (τ.map x) = U μ x) {b : ℝ} {A' : Form1 N (SequenceAverages.N0 S')} {ψ' : Form0 N (SequenceAverages.N0 S')}
    (hA : IsMoveField Q' j X' U' b A' ψ') : IsMoveField Q j X U b (pullForm τ X A') fun x => ψ' (τ.map x) := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  obtain ⟨hNj, hNj'⟩ := hs.large_of_le hj
  have hsp : sp S'.L S'.k j = sp S.L S.k j := by rw [hs.L_eq, hs.k_eq]
  have e1 : sup0On S' X' ψ' = sup0On S X fun x => ψ' (τ.map x) := sup0On_map τ hWW fun _ _ => rfl
  have e2 : holder0On S' X' j U' Q.βd ψ' = holder0On S X j U Q.βd fun x => ψ' (τ.map x) := by
    obtain ⟨C, hC, hCe⟩ := RetainedUnit.cubes_odd hX.isCubeUnion rfl
    obtain ⟨C', hC', hCe'⟩ := RetainedUnit.cubes_odd hX'.isCubeUnion (H := Blocks.half S.L (S.mM + j)) (by rw [hs.L_eq, hs.mM_eq])
    have ht : ∀ {T : SeqDom} {Y : Set (Tor (ellT T.L T.mT))},
        (fun (_ : Unit) (x x' : Site (SequenceAverages.N0 T)) => pairBox T siteOffsets siteOffsets_nonempty x x' ⊆ Y) =
        fun _ x x' => True ∧ pairBox T siteOffsets siteOffsets_nonempty x x' ⊆ Y := fun {T Y} => by funext _ x x'; simp
    unfold holder0On
    rw [ht, ht]
    clear hA e1
    subst hCe hCe'
    exact holderOn_map τ (by omega) (by omega) hs.L_eq hC hC' hW hWW (fun _ : Unit => siteOffsets)
      (fun _ => siteOffsets_nonempty) (fun _ => by simp [siteOffsets]) (fun _ o ho κ => by simp [siteOffsets] at ho; subst ho; simp) (fun _ => True)
      (Equiv.refl Unit) (fun _ => Iff.rfl) (fun _ ν => by simp [siteOffsets]) j hNj hNj' (fun μ y h1 h2 => hU μ y ⟨h1, h2⟩) Q.βd _ _ fun _ y _ => rfl
  refine ⟨fun μ x => ?_, fun x => hA.fun_mem _, fieldBounds_pull τ hs hW hWW hj hX.isCubeUnion hX'.isCubeUnion hU (hβ ▸ hA.form), ?_, ?_⟩
  · unfold pullForm
    split_ifs
    · exact hA.form_mem _ _
    · exact (G.lieCSubmodule hG).zero_mem
  · rw [← e1, ← hsp]; exact hA.fun_sup
  · rw [← e2, ← hsp, ← hβ]; exact hA.fun_holder

include hs hW hWW in
/-- **The moved pairs correspond**, for the pullback of the field of the move. -/
theorem PairsMatch.moved (hG : G.LieInput) {p : RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N}
    {p' : RetainedSmallField.PairOn (N := N) S' X' × SupportedConfig S' (fineSet S' X') N} (hp : PairsMatch τ p p') (A' : Form1 N (SequenceAverages.N0 S'))
    (ψ' : Form0 N (SequenceAverages.N0 S')) :
    PairsMatch τ (movedPair S hG p.1 (pullForm τ X A') fun x => ψ' (τ.map x), p.2) (movedPair S' hG p'.1 A' ψ', p'.2) := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  -- the configuration of a move at the bonds
  have hE : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S') A' (pairConfig S' p'.1) (τ.σ μ) (τ.map x) = expMul (aC S) (pullForm τ X A') (pairConfig S p.1) μ x := fun μ x hx => by
    show expU ((Complex.I * aC S') • A' (τ.σ μ) (τ.map x)) * pairConfig S' p'.1 (τ.σ μ) (τ.map x) = expU ((Complex.I * aC S) • pullForm τ X A' μ x) * pairConfig S p.1 μ x
    rw [hp.cfg μ x hx, hs.aC_eq, show pullForm τ X A' μ x = A' (τ.σ μ) (τ.map x) from ite_eq_left hx]
  -- the second entry is affine in the function
  have hψ : ∀ {T : SeqDom} (U : Config N (SequenceAverages.N0 T)) (J B : Form1 N (SequenceAverages.N0 T)) (φ : Form0 N (SequenceAverages.N0 T)) μ x,
      movedSecond T hG U J B φ μ x = J μ x + (current (aC T) hG (expMul (aC T) B U) μ x - current (aC T) hG U μ x) + D0 (aC T) U φ μ x := fun {T} U J B φ μ x => by
    rw [← movedSecond_zero T hG U J B μ x]
    have h0 : D0 (aC T) U (0 : Form0 N (SequenceAverages.N0 T)) μ x = 0 := by
      simp only [D0, Dfw, Pi.zero_apply, Ad, mul_zero, zero_mul, sub_zero, smul_zero]
    unfold movedSecond
    rw [h0]; abel
  refine ⟨fun μ x hx => ?_, fun μ x hx => ?_, hp.real⟩
  · refine (configValue_on S' _ ((bond_map_iff τ hs hW hWW (hW hx.1)).2 hx)).trans (Eq.trans ?_ (configValue_on S _ hx).symm)
    show MovedPlaquette.move (pairConfig S' p'.1) A' (SequenceAverages.a0 S') (τ.σ μ) (τ.map x) =
      MovedPlaquette.move (pairConfig S p.1) (pullForm τ X A') (SequenceAverages.a0 S) μ x
    rw [DirectAction.move_eq_expMul, DirectAction.move_eq_expMul]
    exact hE μ x hx
  · refine (formValue_on S' _ ((bond_map_iff τ hs hW hWW (hW hx.1.1)).2 hx.1)).trans (Eq.trans ?_ (formValue_on S _ hx.1).symm)
    show movedSecond S' hG (pairConfig S' p'.1) (formValue S' X' p'.1.2) A' ψ' (τ.σ μ) (τ.map x) =
      movedSecond S hG (pairConfig S p.1) (formValue S X p.1.2) (pullForm τ X A') (fun x => ψ' (τ.map x)) μ x
    rw [hψ, hψ, hp.form μ x hx, current_map τ hG hs hW hWW hE hx, current_map τ hG hs hW hWW hp.cfg hx]
    congr 1
    show (aC S')⁻¹ • (Ad (pairConfig S' p'.1 (τ.σ μ) (τ.map x)) (ψ' (τ.map x + CoreLean.unit _ (τ.σ μ))) - ψ' (τ.map x)) =
      (aC S)⁻¹ • (Ad (pairConfig S p.1 μ x) (ψ' (τ.map (x + CoreLean.unit _ μ))) - ψ' (τ.map x))
    rw [hp.cfg μ x hx.1, hs.aC_eq, τ.map_add_unit (by omega) (by omega) μ (hW hx.1.1) (hW hx.1.2)]

end Move

/-! ### The domains -/

/-- A union of cubes of `π_m` is a union of cubes of `π_j`, `j ≤ m`. -/
theorem isCubeUnion_of_le {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j m : ℕ} (hjm : j ≤ m) (hm : m ≤ S.k) (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) m) X) :
    IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X := by
  induction m, hjm using Nat.le_induction with
  | base => exact hX
  | succ m _ ih => exact ih ((Nat.le_succ m).trans hm) (cubeUnion_n hm hX)

/-- **A domain in the image of a union of cubes is the image of a domain.** -/
theorem exists_domain_map (τ : GridMap S S' n X₀) (hs : SameScales S S' n) {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))}
    (hW : fineSet S X ⊆ X₀) (hWW : τ.map '' fineSet S X = fineSet S' X') {j : ℕ} (hj : j ≤ n) (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X)
    {Y' : Set (Tor (ellT S'.L S'.mT))} (hY' : IsLocDomain S' j Y') (hYX : Y' ⊆ X') :
    ∃ Y ⊆ X, IsLocDomain S j Y ∧ τ.map '' fineSet S Y = fineSet S' Y' := by
  have hjS : j ≤ S.k := (hj.trans (Nat.le_succ n)).trans hs.lt_k
  have hjS' : j ≤ S'.k := hs.k_eq ▸ hjS
  have hjn : j ≤ n + 1 := hj.trans (Nat.le_succ n)
  rcases Y'.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, ⟨∅, empty_subset _, by simp [cubesOf], fun c hc => absurd hc (notMem_empty c)⟩, by simp [RetainedSmallField.fineSet]⟩
  set A := scaleCubesIn S hjS X with hA
  set B' := scaleCubesIn S' hjS' Y' with hB'
  have eA : gset S j A = X := gset_cubesIn hjS hX
  have eB' : gset S' j B' = Y' := gset_cubesIn hjS' hY'.isCubeUnion
  have hrA : ∀ c ∈ A, refSite (N := SequenceAverages.N0 S) S.L S.mM j c ∈ fineSet S X := fun c hc => by
    show S.ef _ ∈ X
    rw [← eA, ef_mem_gset_iff hjS, ← centre_eq_refSite S hjS c, CubeGrid.cubeOf_centre (g := stepGrid S hjS) c]
    exact hc
  have hAX : A ⊆ cubeS S X₀ j := fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hW (hrA c hc)⟩
  have hcube : ∀ x ∈ fineSet S X, (stepGrid S hjS).cubeOf x ∈ A := fun x hx => (ef_mem_gset_iff hjS).1 (eA.symm ▸ hx)
  have hmap : ∀ x ∈ fineSet S X, (stepGrid S' hjS').cubeOf (τ.map x) = cubeφ τ j ((stepGrid S hjS).cubeOf x) := fun x hx =>
    (cubeOf_map τ hs.k_eq hs.L_eq hs.mM_eq hs.lt_k hjn hjS hjS' (hW hx) (hAX (hcube x hx))).2 rfl
  have hfY : ∀ y, y ∈ fineSet S' Y' ↔ (stepGrid S' hjS').cubeOf y ∈ B' := fun y => by
    show S'.ef y ∈ Y' ↔ _
    rw [← ef_mem_gset_iff hjS', eB']
  obtain ⟨B, hB⟩ : ∃ B : Finset (scaleGrid S j).Idx, ∀ c, c ∈ B ↔ c ∈ A ∧ cubeφ τ j c ∈ B' := ⟨A.filter fun c => cubeφ τ j c ∈ B', fun c => Finset.mem_filter⟩
  have hBA : B ⊆ A := fun c hc => ((hB c).1 hc).1
  have eB : B.image (cubeφ τ j) = B' := by
    ext c'
    constructor
    · intro h
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
      exact ((hB c).1 hc).2
    · intro hc'
      have h1 : (stepGrid S' hjS').cubeOf ((stepGrid S' hjS').centre c') = c' := CubeGrid.cubeOf_centre (g := stepGrid S' hjS') c'
      have h2 : (stepGrid S' hjS').centre c' ∈ fineSet S' Y' := (hfY _).2 (h1.symm ▸ hc')
      obtain ⟨x, hx, hxe⟩ := hWW.ge (preimage_mono hYX h2)
      have h3 := hmap x hx
      rw [hxe, h1] at h3
      exact Finset.mem_image.2 ⟨_, (hB _).2 ⟨hcube x hx, h3 ▸ hc'⟩, h3.symm⟩
  have hBc : (scaleGrid S j).Conn B := by
    refine ((cubeIso τ hs.k_eq hs.L_eq hs.mM_eq hs.lt_k hs.wide hs.wide' hjn).conn_iff (hBA.trans hAX)).1 ?_
    rw [eB]
    exact conn_cubesIn hjS' hY' hne
  have hYX₁ : gset S j B ⊆ X := (gset_mono hBA).trans eA.subset
  refine ⟨gset S j B, hYX₁, isLocDomain_gset hjS hBc, ?_⟩
  have hiff : ∀ x ∈ fineSet S X, τ.map x ∈ fineSet S' Y' ↔ x ∈ fineSet S (gset S j B) := fun x hx => by
    rw [hfY, hmap x hx]
    refine Iff.trans ?_ (ef_mem_gset_iff hjS).symm
    exact ⟨fun h => (hB _).2 ⟨hcube x hx, h⟩, fun h => ((hB _).1 h).2⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hiff x (preimage_mono hYX₁ hx)).2 hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hWW.ge (preimage_mono hYX hy)
    exact ⟨x, (hiff x hx).1 hy, rfl⟩

/-! ### The classes -/

/-- **The sets of pairs of the scale `j` are carried by the grid map**, on the domains in `W`. -/
def CarriedBy (τ : GridMap S S' n X₀) (W : Set (Tor (ellT S.L S.mT))) (j : ℕ) (𝒪 : RealPairSets S N) (𝒪' : RealPairSets S' N) : Prop :=
  ∀ X ⊆ W, IsLocDomain S j X → ∀ X', IsLocDomain S' j X' → τ.map '' fineSet S X = fineSet S' X' → ∀ p ∈ 𝒪 X, ∀ p', PairsMatch τ p p' → p' ∈ 𝒪' X'

/-- **The pairs all whose moves lie in a class are carried**, if the class is. -/
theorem CarriedBy.moveArgs {hG : G.LieInput} {Q : PairSetting hG S} {Q' : PairSetting hG S'} (hβ : Q'.βd = Q.βd) {τ : GridMap S S' n X₀} (hs : SameScales S S' n)
    {W : Set (Tor (ellT S.L S.mT))} (hW : fineSet S W ⊆ X₀) {j : ℕ} (hj : j ≤ n) {b : ℝ} {𝒪 : RealPairSets S N} {𝒪' : RealPairSets S' N} (h𝒪 : CarriedBy τ W j 𝒪 𝒪') :
    CarriedBy τ W j (WilsonLoop.moveArgs Q j b 𝒪) (WilsonLoop.moveArgs Q' j b 𝒪') := by
  intro X hXW hX X' hX' hWW p hp p' hpp A' ψ' hA
  have hXX := (preimage_mono hXW).trans hW
  exact h𝒪 X hXW hX X' hX' hWW _ (hp _ _ (isMoveField_pull τ hs hXX hWW hβ hj hX hX' hpp.real hA)) _ (hpp.moved τ hs hXX hWW hG A' ψ')

omit [NeZero N] in
/-- The restrictions of corresponding pairs correspond. -/
theorem PairsMatch.restrict {τ : GridMap S S' n X₀} (hs : SameScales S S' n) {X Y : Set (Tor (ellT S.L S.mT))} {X' Y' : Set (Tor (ellT S'.L S'.mT))} (hW : fineSet S X ⊆ X₀)
    (hYX : Y ⊆ X) (hYY : τ.map '' fineSet S Y = fineSet S' Y') {p : RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N}
    {p' : RetainedSmallField.PairOn (N := N) S' X' × SupportedConfig S' (fineSet S' X') N} (hp : PairsMatch τ p p') :
    PairsMatch τ (restrictPairTo S X Y p.1, restrictRealTo S X Y p.2) (restrictPairTo S' X' Y' p'.1, restrictRealTo S' X' Y' p'.2) := by
  have hWY := (preimage_mono hYX).trans hW
  have hb : ∀ {μ x}, x ∈ bondsOf (fineSet S Y) μ → x ∈ bondsOf (fineSet S X) μ := fun h => ⟨preimage_mono hYX h.1, preimage_mono hYX h.2⟩
  have hb' : ∀ {μ x}, x ∈ bondsOf (fineSet S Y) μ → τ.map x ∈ bondsOf (fineSet S' Y') (τ.σ μ) := fun h => (bond_map_iff τ hs hWY hYY (hWY h.1)).2 h
  refine ⟨fun μ x hx => ?_, fun μ x hx => ?_, fun μ x hx => ?_⟩
  · exact (configValue_on S' _ (hb' hx)).trans ((hp.cfg μ x (hb hx)).trans (configValue_on S (restrictPairTo S X Y p.1).1 hx).symm)
  · exact (formValue_on S' _ (hb' hx.1)).trans ((hp.form μ x (isInteriorBond_mono (preimage_mono hYX) hx)).trans (formValue_on S (restrictPairTo S X Y p.1).2 hx.1).symm)
  · exact (configValue_on S' _ (hb' hx)).trans ((hp.real μ x (hb hx)).trans (configValue_on S (restrictRealTo S X Y p.2) hx).symm)

/-- **The classes of the recursion are carried**, if the sets `𝒟_m` are. -/
theorem carriedBy_pairClass {hG : G.LieInput} {Q : PairSetting hG S} {Q' : PairSetting hG S'} (hβ : Q'.βd = Q.βd) {τ : GridMap S S' n X₀} (hs : SameScales S S' n)
    {W : Set (Tor (ellT S.L S.mT))} (hW : fineSet S W ⊆ X₀) {b : ℝ} {𝒟 : ℕ → RealPairSets S N} {𝒟' : ℕ → RealPairSets S' N} {m₀ : ℕ} (hm₀ : m₀ ≤ n + 1)
    (h𝒟 : ∀ m ≤ m₀, CarriedBy τ W m (𝒟 m) (𝒟' m)) : ∀ m ≤ m₀, CarriedBy τ W m (pairClass Q b 𝒟 m) (pairClass Q' b 𝒟' m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm X hXW hX X' hX' hWW p hp p' hpp
    obtain ⟨h1, h2⟩ := mem_pairClass.1 hp
    refine mem_pairClass.2 ⟨h𝒟 m hm X hXW hX X' hX' hWW p h1 p' hpp, fun j hj hj1 Y' hY' hd => ?_⟩
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (hj.trans_le (hm.trans hm₀))
    have hXX := (preimage_mono hXW).trans hW
    obtain ⟨Y, hYX, hY, hYY⟩ := exists_domain_map τ hs hXX hWW hjn (isCubeUnion_of_le hj.le ((hm.trans hm₀).trans hs.lt_k) hX.isCubeUnion) hd hY'
    exact (ih j hj (hj.le.trans hm)).moveArgs hβ hs hW hjn Y (hYX.trans hXW) hY Y' hd hYY _ (h2 j hj hj1 Y hYX hY) _ (hpp.restrict hs hXX hYX hYY)

end CoreLean.WilsonLoop

end
