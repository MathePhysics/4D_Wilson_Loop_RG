module

public import CoreLean.LB1
public import CoreLean.DetIII
public import CoreLean.ParamTermHolo

@[expose] public section

/-!
# `lem:determinant-polymers`(ii): `E^d(X)` is holomorphic in the forms at a fixed gauge field

Along a complex-linear family `w ↦ v + φw` of `𝔤^c`-valued forms at a fixed gauge field `U`:

* `admissible_nhds`: admissibility on a set is an open condition in `w` (finitely many conditions, each open by the
  locality of the domains);
* `extendParam_map`: the parameters `t1_σ` are those `extendParam` gives on the cells of `σ`;
* `fbS_joint`: `(w, t) ↦ l_b(t1_σ)` at `Quad.move U (v + φw)` is holomorphic on the open set of the pairs at which the
  quadruple is admissible on `Y⁻` and `|t| < e^{κ₁'}`, by `cparam_holo` with the combined linear maps
  `(w, t) ↦ t|_σ` and `(w, t) ↦ φw`;
* `Ed_analyticAt`: `w ↦ E^d(X)` is holomorphic at every `w` at which the quadruple is admissible on `X⁻`: each
  `l_{b,σ(X,b)}` is the term of a jointly holomorphic family (`term_holo`), the set being stable under changing one
  parameter to a number of modulus at most `1 < e^{κ₁ + 1}`.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)
local notation "Fm" => (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

omit [NeZero N] in
/-- **Admissibility is an open condition** along a family of `𝔤^c`-valued forms. -/
lemma admissible_nhds {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔)
    {Y : Set Fine} (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (φ : W →L[ℂ] Fm) (hv : ∀ w, LieCQuad G (v + φ w)) {w₀ : W}
    (hadm : Admissible hD RW 𝔔 Y (Quad.move U (v + φ w₀))) :
    ∀ᶠ w in nhds w₀, Admissible hD RW 𝔔 Y (Quad.move U (v + φ w)) := by
  have hcv : Continuous fun w : W => v + φ w := continuous_const.add φ.continuous
  have hall : ∀ k : Cube S hM hR × Fin (RW + 1), ∀ᶠ w in nhds w₀,
      (toDomainsDirichlet S hM hR hD).InD k.1 → enl k.1 ((k.2 : ℕ) + 9) ⊆ Y →
        Quad.move U (v + φ w) ∈ 𝔔 k.1 (k.2 : ℕ) := by
    intro k
    by_cases hk : (toDomainsDirichlet S hM hR hD).InD k.1 ∧ enl k.1 ((k.2 : ℕ) + 9) ⊆ Y
    · have h0 := hloc.2 k.1 k.2 U (v + φ w₀) (hv w₀) (hadm k.1 k.2 hk.1 (Nat.le_of_lt_succ k.2.2) hk.2)
      filter_upwards [(hcv.tendsto w₀).eventually h0] with w hw _ _ using hw (hv w)
    · exact Filter.Eventually.of_forall fun w h1 h2 => absurd ⟨h1, h2⟩ hk
  filter_upwards [Filter.eventually_all.mpr hall] with w hw q r hq hr hsub
  exact hw (q, ⟨r, Nat.lt_succ_of_le hr⟩) hq hsub

omit [NeZero N] in
/-- A cell of `σ`, as a cell of the torus, lies in `σ₀(b)`. -/
lemma mem_sig0_of_map {b : SequenceIndex.LBond S} {σ : Finset (Pb hmn b)} {c : Torus}
    (hc : c ∈ σ.map ⟨Subtype.val, Subtype.val_injective⟩) : c ∈ sig0 hmn b := by
  obtain ⟨c', -, rfl⟩ := Finset.mem_map.1 hc
  exact c'.2

omit [NeZero N] in
/-- A cell of the torus lies in `σ` (as a cell of the torus) iff it lies in `σ₀(b)` and in `σ`. -/
lemma mem_map_iff {b : SequenceIndex.LBond S} {σ : Finset (Pb hmn b)} {c : Torus} (h0 : c ∈ sig0 hmn b) :
    c ∈ σ.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ (⟨c, h0⟩ : Pb hmn b) ∈ σ := by
  constructor
  · intro hc
    obtain ⟨c', hc', he⟩ := Finset.mem_map.1 hc
    have : c' = ⟨c, h0⟩ := Subtype.ext he
    rwa [← this]
  · intro hc
    exact Finset.mem_map.2 ⟨_, hc, rfl⟩

omit [NeZero N] in
/-- **The parameters `t1_σ` as extended parameters on the cells of `σ`.** -/
lemma extendParam_map (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (g : Pb hmn b → ℂ) :
    extendParam (σ.map ⟨Subtype.val, Subtype.val_injective⟩) (fun c => g ⟨c.1, mem_sig0_of_map hmn c.2⟩) =
      extP hmn b (restrP σ g) := by
  funext c
  unfold extendParam extP restrP
  by_cases h0 : c ∈ sig0 hmn b
  · by_cases hσ : (⟨c, h0⟩ : Pb hmn b) ∈ σ
    · have hc := (mem_map_iff hmn h0).2 hσ
      simp only [hc, h0, hσ, ↓reduceDIte, ↓reduceIte]
    · have hc : c ∉ σ.map ⟨Subtype.val, Subtype.val_injective⟩ := fun h => hσ ((mem_map_iff hmn h0).1 h)
      simp only [hc, h0, hσ, ↓reduceDIte, ↓reduceIte]
  · have hc : c ∉ σ.map ⟨Subtype.val, Subtype.val_injective⟩ := fun h => h0 (mem_sig0_of_map hmn h)
    simp only [hc, h0, ↓reduceDIte]

/-- The open set of the pairs `(w, t)` at which the quadruple is admissible on `Y` and `|t| < e^{κ'}`. -/
def jointSet {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (Y : Set Fine)
    (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] Fm) (b : SequenceIndex.LBond S) (κp : ℝ) : Set (W × (Pb hmn b → ℂ)) :=
  {p | Admissible hD RW 𝔔 Y (Quad.move U (v + φ p.1)) ∧ ∀ i, ‖p.2 i‖ < Real.exp κp}

omit [NeZero N] in
lemma jointSet_open {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔)
    (Y : Set Fine) (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (φ : W →L[ℂ] Fm) (hv : ∀ w, LieCQuad G (v + φ w)) (b : SequenceIndex.LBond S) (κp : ℝ) :
    IsOpen (jointSet (hD := hD) (RW := RW) (𝔔 := 𝔔) hmn Y U v φ b κp) := by
  have h1 : IsOpen {w : W | Admissible hD RW 𝔔 Y (Quad.move U (v + φ w))} :=
    isOpen_iff_mem_nhds.2 fun w hw => admissible_nhds hloc U v φ hv hw
  have h2 : IsOpen {t : Pb hmn b → ℂ | ∀ i, ‖t i‖ < Real.exp κp} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).norm) continuous_const
  exact (h1.preimage continuous_fst).inter (h2.preimage continuous_snd)

omit [NeZero N] in
lemma jointSet_stable {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (Y : Set Fine)
    (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] Fm) (b : SequenceIndex.LBond S) {κp : ℝ} (hκ : 0 < κp) :
    StableSet (jointSet (hD := hD) (RW := RW) (𝔔 := 𝔔) hmn Y U v φ b κp) := by
  intro p hp a z hz
  refine ⟨hp.1, fun i => ?_⟩
  by_cases h : i = a
  · subst h
    simp only [Function.update_self]
    exact hz.trans_lt (Real.one_lt_exp_iff.2 hκ)
  · simp only [Function.update_of_ne h]
    exact hp.2 i

include hG in
/-- **`(w, t) ↦ l_b(t1_σ)` is jointly holomorphic** on the set of the pairs at which the quadruple is admissible on
`Y⁻` and `|t| < e^{κ₁'}`. -/
theorem fbS_jointW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔) {C δ : ℝ} {I : Type}
    {ω : I → RWalk hD RW} {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (hδ : 0 < δ) (b : SequenceIndex.LBond S)
    (σ : Finset (Pb hmn b)) {κp : ℝ} (hκ : 0 ≤ κp) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {Y : Set Torus}
    (hY : Ysig hmn b σ ⊆ Y) {Wf : Set Fine} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ Wf)
    (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (φ : W →L[ℂ] Fm) (hv : ∀ w, LieCQuad G (v + φ w)) :
    AnalyticOnNhd ℂ (fun p : W × (Pb hmn b → ℂ) => fbS hG hmn ω K b σ (Quad.move U (v + φ p.1)) p.2)
      (jointSet (hD := hD) (RW := RW) (𝔔 := 𝔔) hmn Wf U v φ b κp) := by
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dks := dataKind_isSeminormKind (N := N) (S := S)
  intro p₁ hp₁
  set σ' : Finset Torus := σ.map ⟨Subtype.val, Subtype.val_injective⟩
  set toP : σ' → Pb hmn b := fun c => ⟨c.1, mem_sig0_of_map hmn c.2⟩
  -- the combined linear maps
  set τ : (W × (Pb hmn b → ℂ)) →L[ℂ] (σ' → ℂ) :=
    ContinuousLinearMap.pi fun c => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Pb hmn b => ℂ) (toP c)).comp
      (ContinuousLinearMap.snd ℂ W (Pb hmn b → ℂ))
  set φ' : (W × (Pb hmn b → ℂ)) →L[ℂ] Fm := φ.comp (ContinuousLinearMap.fst ℂ W (Pb hmn b → ℂ))
  set t' : σ' → ℂ := fun c => p₁.2 (toP c)
  have hpwG : ∀ s : Torus → ℂ, (∀ c, ‖s c‖ ≤ Real.exp κp) → ∀ ι y y',
      ‖cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) s (ω ι)‖ ≤
        Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y') := fun s hs ι y y' =>
    paramP_walks hD h4L hMw hn hmn _ s hκ hδ hδM (fun c _ => hs c) (ω ι) y y'
  have hXσ : ∀ ι, (∀ c ∈ cellsP hmn (cell (piSide (S := S) m n) (kb m n b)) (ω ι), c ∈ σ') →
      (ω ι).X ⊆ Wf := fun ι h => by
    refine hW _ ((Xplus_sub_YSigma hmn (piSide_pos m n) (ω ι) h).trans ?_)
    rintro y (hy | hy)
    · exact hY (Or.inl hy)
    · obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.1 hc
      exact hY (Or.inr (Set.mem_iUnion₂.2 ⟨c', hc', hyc⟩))
  have hv' : ∀ w', LieCQuad G ((v + φ p₁.1) + φ' w') := fun w' => by
    have h := hv (p₁.1 + w'.1)
    rw [map_add, ← add_assoc] at h
    exact h
  have ht' : ∀ c, ‖t' c‖ < Real.exp κp := fun c => hp₁.2 _
  -- each series is holomorphic at `p₁`
  have hL : ∀ f : E, AnalyticAt ℂ (fun p : W × (Pb hmn b → ℂ) =>
      Lfun hmn ω K b (extP hmn b (restrP σ p.2)) (Quad.move U (v + φ p.1)) f) p₁ := fun f => by
    have h0 := cparam_holo (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) hK dk dk dks dks hδ hloc hpwG σ'
      hXσ U t' (v + φ p₁.1) f τ φ' ht' hv' hp₁.1
    have hsub : AnalyticAt ℂ (fun p : W × (Pb hmn b → ℂ) => p - p₁) p₁ := analyticAt_id.sub analyticAt_const
    refine (AnalyticAt.comp_of_eq h0 hsub (by simp)).congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, Lfun]
    have he : extendParam σ' (t' + τ (p - p₁)) = extP hmn b (restrP σ p.2) := by
      rw [← extendParam_map hmn b σ p.2]
      congr 1
      funext c
      simp [t', τ, toP]
    have hq : v + φ p₁.1 + φ' (p - p₁) = v + φ p.1 := by
      simp only [φ', ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
        map_sub]
      abel
    rw [he, hq]
  unfold fbS lb
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have hlin : (fun Z : E => (basisC hG).coord i (projC hG (Z b))) =
      ((basisC hG).coord i).toContinuousLinearMap.comp ((projC hG).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceIndex.LBond S => Mat) b)) := by
    funext Z; rfl
  have hA : ∀ Z : E, AnalyticAt ℂ (fun Z : E => (basisC hG).coord i (projC hG (Z b))) Z := fun Z => by
    rw [hlin]; exact ContinuousLinearMap.analyticAt _ _
  exact AnalyticAt.comp (g := fun Z : E => (basisC hG).coord i (projC hG (Z b)))
    (f := fun p : W × (Pb hmn b → ℂ) => Lfun hmn ω K b (extP hmn b (restrP σ p.2)) (Quad.move U (v + φ p.1))
      (Pi.single (M := fun _ => Mat) b ((basisC hG i : VC hG) : Mat))) (hA _) (hL _)

include hG in
/-- **`(w, t) ↦ l_b(t1_σ)` is jointly holomorphic** on the pairs at which the quadruple is admissible on `Y⁻` and
`|t| < e^{κ₁'}` (`fbS_jointW`). -/
theorem fbS_joint (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔) {C δ : ℝ} {I : Type}
    {ω : I → RWalk hD RW} {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (hδ : 0 < δ) (b : SequenceIndex.LBond S)
    (σ : Finset (Pb hmn b)) {κp : ℝ} (hκ : 0 ≤ κp) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {Y : Set Torus}
    (hY : Ysig hmn b σ ⊆ Y) (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (φ : W →L[ℂ] Fm) (hv : ∀ w, LieCQuad G (v + φ w)) :
    AnalyticOnNhd ℂ (fun p : W × (Pb hmn b → ℂ) => fbS hG hmn ω K b σ (Quad.move U (v + φ p.1)) p.2)
      (jointSet (hD := hD) (RW := RW) (𝔔 := 𝔔) hmn (Yminus (S := S) (S.ef ⁻¹' Y)) U v φ b κp) :=
  fbS_jointW hG hmn h4L hMw hn hRM hloc hK hδ b σ hκ hδM hY (fun _ h => X_sub_Yminus h) U v φ hv

include hG in
/-- **`lem:determinant-polymers`(ii), holomorphy: at a fixed gauge field `E^d(X)` is a holomorphic function of the
forms**, at every point of a complex-linear family of `𝔤^c`-valued forms at which the quadruple is admissible on
`X⁻`. -/
theorem Ed_analyticAtW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔) {C δ : ℝ} {I : Type}
    {ω : I → RWalk hD RW} {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (hδ : 0 < δ) {κ₁ : ℝ} (hκ : 1 ≤ κ₁)
    (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) (Sset : Finset (SequenceIndex.LBond S)) (X : Finset Torus)
    (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (φ : W →L[ℂ] Fm) (hv : ∀ w, LieCQuad G (v + φ w)) {w₀ : W} {Wf : Set Fine}
    (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → ω₁.X ⊆ Wf)
    (hadm : Admissible hD RW 𝔔 Wf (Quad.move U (v + φ w₀))) :
    AnalyticAt ℂ (fun w => Ed hG hmn ω K Sset X (Quad.move U (v + φ w))) w₀ := by
  have hκp : 0 < κ₁ + 1 := by linarith
  unfold Ed
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun b hb => ?_)
  have hbX := (Finset.mem_filter.1 hb).2
  set Y : Set Torus := ⋃ c ∈ X, cell (piSide (S := S) m n) c
  have hF := fbS_jointW hG hmn h4L hMw hn hRM hloc hK hδ b (sigX hmn X b) hκp.le hδM (Ysig_sub hmn b hbX) hW U v φ
    hv
  refine term_holo (jointSet_open hmn hloc _ U v φ hv b (κ₁ + 1)) (jointSet_stable hmn _ U v φ b hκp)
    (Finset.univ : Finset (Pb hmn b)).toList (sigX hmn X b) hF ⟨hadm, fun i => ?_⟩
  simp only [Pi.zero_apply, norm_zero]
  exact Real.exp_pos _

include hG in
/-- **`lem:determinant-polymers`(ii), holomorphy**, at a quadruple admissible on `X⁻` (`Ed_analyticAtW`). -/
theorem Ed_analyticAt (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m)
    (hn : S.Ω (n + 1) = ∅) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (hloc : IsLocalDomains G 𝔔) {C δ : ℝ} {I : Type}
    {ω : I → RWalk hD RW} {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K) (hδ : 0 < δ) {κ₁ : ℝ} (hκ : 1 ≤ κ₁)
    (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) (Sset : Finset (SequenceIndex.LBond S)) (X : Finset Torus)
    (U : Config N (SequenceAverages.N0 S)) (v : Fm) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (φ : W →L[ℂ] Fm) (hv : ∀ w, LieCQuad G (v + φ w)) {w₀ : W}
    (hadm : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c))
      (Quad.move U (v + φ w₀))) :
    AnalyticAt ℂ (fun w => Ed hG hmn ω K Sset X (Quad.move U (v + φ w))) w₀ :=
  Ed_analyticAtW hG hmn h4L hMw hn hRM hloc hK hδ hκ hδM Sset X U v φ hv (fun _ h => X_sub_Yminus h) hadm

end WalkFamilies

end CoreLean
