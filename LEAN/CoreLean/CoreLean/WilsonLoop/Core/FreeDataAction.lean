module

public import CoreLean.WilsonLoop.Core.DataActionRows
public import CoreLean.WilsonLoop.Core.FreeHessian
public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic
public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.SupportNumbers
public import CoreLean.WilsonLoop.Core.SupportedMinimalOrbit

/-!
# The least action near a field with small plaquettes

Core `prop:free-data`, "The function": on the minimal sequence of `Z` the least action
`V ↦ A_Z(U_{n,Z}(V))` is, near every field `V` with small plaquettes, a holomorphic function `Φ(B)`
of the variation `e^{iB}V`, with the gradient of `lem:data-action`(ii) and the second derivative
`𝖰` of `lem:free-hessian`.

## Main definitions

* `CubeTestParams.IsFreeDataAction`: `Φ` is this function.

## Main statements

* `Scales.PlaqSmallOn.of_expU`: the plaquettes of `e^{iB}V`.
* `SupportNumbers.supportedMinimalField_freeSupported`: `U_{n,Z}(V)` minimises the action on the
  support, with the cutoff of the support numbers.
* `SupportNumbers.exists_isDataAction_freeSeq`: `lem:data-action` on the minimal sequence of `Z`.
* `SupportNumbers.exists_isFreeDataAction`: the function `Φ` exists.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedVariational BlockFormDirichlet BlockFormDirichlet.LayerBump
  WalkLocal PairConcrete ConcretePairing PotentialOrders DomainSeq
  _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {hG : G.LieInput} {r : ℝ} {hr : G.IsLogRadius r}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace SupportNumbers

variable {C : CubeSystem} (s : SupportNumbers hG C.L) {K : MinimiserConstants G r C.L}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}
  {V : GField G (C.cellNum n)} {ε : ℝ} {eMc : ℕ}

omit [ConnectedSpace G.carrier] in
/-- **The minimal sequence of `Z` satisfies the hypotheses of the theorems on supports.** -/
theorem collar_freeSeq (hL : 28 ≤ C.L) (hs : s.thresholds.Holds K) (heMc : eMc ≤ C.mT)
    (hMc : C.L * K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (hZ : (C.pi n hn).IsUnion Z) :
    s.m₁ ≤ eMc ∧ C.L * s.R₂ * C.L ^ s.m₁ ≤ C.L ^ eMc ∧ 10 * C.L ^ eMc < C.L ^ C.mT ∧
      RetainedSupportWideCollar ((K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z).toSeqDom
        s.m₁ s.R₂ (C.toTorus Z) := by
  have hpow : C.L ^ s.m₁ ≤ K.M₁ := Nat.pow_le_pow_right C.L_pos hs.e₀_le
  have hR : s.R₂ ≤ K.R₂ := hs.R₀_le
  have hMK : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hcol : (s.R₂ + 1) * C.L ^ s.m₁ ≤ C.L ^ eMc := by
    refine (Nat.mul_le_mul ?_ hpow).trans hMc
    have := Nat.mul_le_mul_right K.R₂ C.three_le_L
    have := K.R₂_pos
    omega
  refine ⟨hs.e₀_le.trans (K.eM₁_le_of_mul_le hMK),
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hpow).trans hMc, ?_,
    (K.cubeTestParams hr hG C eMc heMc).retainedSupportWideCollar_freeSeq K.M₁_pos hcol hM₂ hZ⟩
  calc
    _ < C.L ^ 2 * C.L ^ eMc := Nat.mul_lt_mul_of_pos_right (by nlinarith) (pow_pos C.L_pos _)
    _ = C.L ^ (eMc + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right C.L_pos (by
      have := C.eM₂_add_two_le; have := C.eM_le_mT; omega)

/-- **The free minimiser is a minimiser of the problem on the support**, with the cutoff of the
support numbers (Core `prop:free-data`, "The function"; `thm:minimiser`(i)). -/
theorem supportedMinimalField_freeSupported (hL : 28 ≤ C.L) (hk : K.IsMinimalOrbit hr hG)
    (hs : s.thresholds.Holds K) (heMc : eMc ≤ C.mT)
    (hMc : C.L * K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) (h : C.IsFreeDataRegion n hn Z Λ)
    (hV : C.PlaqSmallOn n hn Z ε V) (h₁ : ε ≤ K.a₁v) (h₂ : s.B₃ * ε ≤ K.a₀v) (h₃ : ε ≤ s.aV1) :
    let P := K.cubeTestParams hr hG C eMc heMc
    let W := Site.cast (P.freeSeq n hn Z).size_eq_N0 '' (Z : Set (Site C.size))
    let V₀ := (cubeData C hr n hn V).toLayer (P.freeSeq n hn Z)
    P.IsFreeDefined 𝔱 n hn Z V ∧ SupportedRegularData (P.freeSeq n hn Z).toSeqDom W V₀ ε ∧
      SupportedMinimalField (P.freeSeq n hn Z).toSeqDom hG W s.aV0 V₀
        (P.freeSupported 𝔱 n hn Z V) := by
  intro P W V₀
  let D := P.freeSeq n hn Z
  have hMK : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hZ := h.isUnion.of_dvd (C.pi_side_dvd_r hn)
  have hH := hk.minimiserHyp_freeSeq (C := C) rfl heMc hMK hM₂ hn hZ
  have hd : P.IsFreeDefined 𝔱 n hn Z V :=
    h.isFreeDefined_of_plaqSmallOn hH.toMinimiserUniquenessHyp hV h₁
  have hε := h.plaqSmallOn_nonneg hV
  obtain ⟨hm, hR, hw, hW⟩ :=
    s.collar_freeSeq (hr := hr) (hn := hn) (Z := Z) hL hs heMc hMc hM₂ hZ
  have hM₁ : 2 * C.L ≤ K.M₁ :=
    C.toScales.two_mul_L_le_sq.trans (Nat.pow_le_pow_right C.L_pos K.two_le_eM₁)
  have hmin := (supportedMinimalField_toSupported_iff hr hH.two_mul_L_le
    (minimalSeq_supportCollar hM₁) hG K.a₀v_pos.le K.a₀v_le_regAvgSmallConst).2
      (CubeTestParams.freeMinimiser_spec hd).1
  let T := retainedBaseReblock D.toSeqDom s.m₁ hm (retained_base_cells hm)
  have hw' : 10 * T.L ^ T.mM < T.L ^ T.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right C.L_pos hm)).trans_lt hw
  have hreg : SupportedRegularData D.toSeqDom W V₀ ε := by
    have hsub : D.Ω 1 ⊆ Z := hH.hasCollar.Ω_one_subset
    have hu := hZ.of_dvd (Scales.grid_side_dvd (S := C.toScales) (e := 1) (e' := C.eM + n)
      (C.one_le_mT.trans le_self_add) _ (by have := C.eM₂_add_two_le; omega))
    have hεd : ε ≤ avgDomainConst N r C.L :=
      ((le_mul_of_one_le_left hε s.one_le_B₃).trans h₂).trans
        (K.a₀v_le_regAvgSmallConst.trans (regAvgSmallConst_le_avgDomainConst G))
    exact (isRegularData_iff_supportedRegularData_of_le_avgDomainConst hr hH.two_mul_L_le hsub hu
      hεd).1 (h.isRegularData_freeSeq P hV)
  have he : T.ef ⁻¹' C.toTorus Z = W := D.ef_preimage_toTorus Z
  have ho := (s.variationalProblem.core.minimalOrbit T rfl rfl
    (retained_background_reblocked_separation D.toSeqDom hm hR) hw' (C.toTorus Z) hW _
    (Data.toLayer_mem (D := D) _) ε hε h₃ (he ▸ hreg)).orbit hG T _
  rw [he] at ho
  exact ⟨hd, hreg, (ho.supportedMinimalField_iff h₂ hs.a₀v_le).1 hmin⟩

omit [ConnectedSpace G.carrier] in
/-- **The fields of `𝔤` on the bonds which meet the box are directions of the expansion** of
`lem:data-action`(iii), for the inner domain of `Z` (Core `lem:free-hessian`). -/
theorem isDataActionDirection_freeSeq (hL : 28 ≤ C.L) (hs : s.thresholds.Holds K)
    (heMc : eMc ≤ C.mT) (hMc : C.L * K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂)
    (h : C.IsFreeDataRegion n hn Z Λ) (h1 : 1 ≤ n) {δ : Fin 4 × Site (C.cellNum n) → LieSpace hG}
    (hδ : ∀ b ∉ C.bondsMeeting n hn Λ, δ b = 0) :
    let D := (K.cubeTestParams hr hG C eMc heMc).freeSeq n hn Z
    IsDataActionDirection (S := D.toSeqDom) G
      (retainedSupportInner D.toSeqDom s.m₁ s.R₁ (C.toTorus Z)) n (D.layerRows hG n δ) := by
  intro D
  have hMK : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  obtain ⟨hm, -, -, hW⟩ := s.collar_freeSeq (hr := hr) hL hs heMc hMc hM₂
    (h.isUnion.of_dvd (C.pi_side_dvd_r hn))
  have hwide := retained_support_inner_wide_of_collar D.toSeqDom s.m₁ s.R₁ s.R₂
    (one_le_two.trans s.two_le_m₁) (s.twentySeven_add_le hL) _ hW
  have hRM : 2 * C.L ≤ 27 * C.L ^ eMc := by
    have : C.L ^ 1 ≤ C.L ^ eMc :=
      Nat.pow_le_pow_right C.L_pos (by have := s.two_le_m₁; omega)
    rw [pow_one] at this
    omega
  refine D.isDataActionDirection_layerRows hn (fun c hc ↦ ?_) fun b hb y hy ↦ ⟨?_, ?_⟩
  · exact retained_of_scale_pos D.toSeqDom _ hRM (retained_nested_wide_margin
      (S := D.toSeqDom) _ hwide) c (hc.symm ▸ h1)
  · exact h.siteNbhd_subset_freeSeq_Ω _ hL hM₂ ((Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMK)
      (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting (not_imp_comm.1 (hδ b) hb)
        (Sym2.mem_iff.2 hy))
  · rw [CubeTestParams.freeSeq_Ω_succ]
    exact Finset.notMem_empty _

/-- **`lem:data-action` on the minimal sequence of `Z`** at the free minimiser of `V` (Core
`prop:free-data`, "The function"). The numbers are chosen before the cube system; `ϱ` is a lower
bound of the separation `27 M_c`. -/
theorem exists_isDataAction_freeSeq {L : ℕ} (s : SupportNumbers hG L) (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG) (hs : s.thresholds.Holds K) :
    ∃ εₛ R Cg ϱ : ℝ, 0 < εₛ ∧ 0 < R ∧ 1 ≤ Cg ∧
    ∀ C : CubeSystem, C.L = L → ∀ (eMc : ℕ) (heMc : eMc ≤ C.mT),
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) → eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)),
      C.IsFreeDataRegion n hn Z Λ →
    ∀ (V : GField G (C.cellNum n)) (ε : ℝ), C.PlaqSmallOn n hn Z ε V → ε ≤ εₛ →
    let P := K.cubeTestParams hr hG C eMc heMc
    let S := (P.freeSeq n hn Z).toSeqDom
    let Ω := retainedSupportInner S s.m₁ s.R₁ (C.toTorus Z)
    let W := Site.cast (P.freeSeq n hn Z).size_eq_N0 '' (Z : Set (Site C.size))
    let V₀ := (cubeData C hr n hn V).toLayer (P.freeSeq n hn Z)
    ∃ φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S),
      IsDataAction hG W (P.freeConfig 𝔱 n hn Z V) V₀ s.aV0 (s.B₃ * ε) R Cg φ ∧
      ∀ j δ, IsDataActionDirection G Ω j δ → VanishesOnNextBlocks j δ →
        HasDataActionExpansion hG W Ω (P.freeConfig 𝔱 n hn Z V) φ j δ := by
  obtain ⟨Cd, εₛ, B₆, _, δ₂, ϱ, Ccf, -, hε, -, -, -, hR, hC, H⟩ := s.dataAction
  have hB := s.B₃_pos
  have hLp : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let b := min (K.a₀v / s.B₃) (1 / (48 * Real.sqrt N) * (L : ℝ)⁻¹ ^ 2 / s.B₃)
  have hb : 0 < b := lt_min (div_pos K.a₀v_pos hB) (by positivity)
  refine ⟨min (min εₛ b) (min K.a₁v s.aV1), _, _, ϱ,
    lt_min (lt_min hε hb) (lt_min K.a₁v_pos s.aV1_pos), hR, hC, ?_⟩
  intro C hCL eMc heMc hMc hϱ hM₂ 𝔱 n hn Z Λ h V ε hV hεs P S Ω W V₀
  subst L
  obtain ⟨⟨hε₁, hε₂⟩, hε₃, hε₄⟩ := le_min_iff.1 hεs |>.imp le_min_iff.1 le_min_iff.1
  obtain ⟨hε₂, hε₅⟩ := le_min_iff.1 hε₂
  have hZ := h.isUnion.of_dvd (C.pi_side_dvd_r hn)
  obtain ⟨hm, hR', hw, hW⟩ :=
    s.collar_freeSeq (hr := hr) (hn := hn) (Z := Z) hL hs heMc hMc hM₂ hZ
  obtain ⟨-, hreg, hmin⟩ := s.supportedMinimalField_freeSupported (𝔱 := 𝔱) hL hk hs heMc hMc hM₂ h
    hV hε₃ ((le_div_iff₀' hB).1 hε₂) hε₄
  have hε₀ := h.plaqSmallOn_nonneg hV
  have he : S.ef ⁻¹' C.toTorus Z = W := (P.freeSeq n hn Z).ef_preimage_toTorus Z
  -- the theorem on the support, for a set of fine sites equal to the preimage of the support
  have H' : ∀ (W' : Set (Site (SequenceAverages.N0 S))), S.ef ⁻¹' C.toTorus Z = W' →
      ∀ U₀ : SupportedConfig S W' N, SupportedRegularData S W' V₀ ε →
      SupportedMinimalField S hG W' s.aV0 V₀ U₀ →
      ∃ φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S),
        IsDataAction hG W' (supportedConfigValue S W' U₀) V₀ s.aV0 (s.B₃ * ε)
          (dataActionRadius N C.L Cd εₛ B₆) (dataActionGradientBound C.L B₆ δ₂) φ ∧
        ∀ j δ, IsDataActionDirection G Ω j δ → VanishesOnNextBlocks j δ →
          HasDataActionExpansion hG W' Ω (supportedConfigValue S W' U₀) φ j δ := by
    rintro _ rfl U₀ hreg' hmin'
    obtain ⟨hΩ, D, F, r₁, -, -, -, hexp, hact⟩ := H S rfl hm hR' le_rfl hϱ hw (C.toTorus Z) hW ε hε₀
      hε₁ ((le_div_iff₀' hB).1 hε₅) V₀ U₀ (Data.toLayer_mem (D := P.freeSeq n hn Z) _) hreg' hmin'
    exact ⟨_, hact.of_reblock, fun j δ hδ hv ↦
      (hexp.2 (C.toTorus Z) hΩ rfl j δ hδ hv).of_reblock⟩
  exact H' W he _ hreg hmin

end SupportNumbers

/-! ### The least action as a function of the variation of the field -/

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- **The plaquettes of `e^{iB}V`**: if those of `V` in `Z` are at most `ε` and `B` has values in
`𝔤`, `‖B‖ ≤ t`, those of `e^{iB}V` in `Z` are at most `ε + 4t`. -/
theorem Scales.PlaqSmallOn.of_expU {S : Scales} {n : ℕ} {hn : n ≤ S.k} {Z : Finset (Site S.size)}
    {V V' : GField G (S.cellNum n)} {ε t : ℝ} (hV : S.PlaqSmallOn n hn Z ε V)
    {B : Fin 4 × Site (S.cellNum n) → Matrix (Fin N) (Fin N) ℂ} (hB : B ∈ rowPolydisc G _ t)
    (h : ∀ b, (V' b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      expU (Complex.I • B b) * V b.1 b.2) :
    S.PlaqSmallOn n hn Z (ε + 4 * t) V' := by
  have hmove μ x : ‖((V' μ x : Matˣ) : Mat) - ((V μ x : Matˣ) : Mat)‖ ≤ t := by
    rw [h (μ, x), Units.val_mul, ← sub_one_mul]
    refine ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (CStarRing.norm_of_mem_unitary (G.unitary _ (V μ x).2)).le)).trans ?_
    exact (norm_expU_I_smul_sub_one_le (hB.1 _).1).trans ((norm_le_pi_norm B _).trans hB.2)
  exact fun p hp ↦ (GField.plaqDev_le_add_of_norm_sub_le hmove p).trans
    (add_le_add (hV p hp) le_rfl)

variable {C : CubeSystem}

/-- **`Φ` is the least action near `V` in exponential coordinates** (Core `prop:free-data`, "The
function", with `lem:data-action`): `Φ(B) = A_Z(U_{n,Z}(e^{iB}V)) - A_Z(U_{n,Z}(V))` for `B` with
values in `𝔤`, `‖B‖ ≤ r`, on the bonds of `T^{(n)}`; it is holomorphic in the `B` with values in
`𝔤ᶜ`. The number `α` is the bound on the plaquettes of `U_{n,Z}(V)`, `Cg` the constant of the
gradient. The second derivative on the fields of the box `Λ` is the bracket `𝖰` of
`lem:free-hessian`, for the inner domain with the block size `L^m` and the setback `R₁`. -/
structure CubeTestParams.IsFreeDataAction (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)
    (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (m R₁ : ℕ) (V : GField G (C.cellNum n))
    (α r Cg : ℝ) (Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ) : Prop where
  /-- `Φ(0) = 0`. -/
  zero : Φ 0 = 0
  /-- `Φ` is holomorphic near each point of the closed polydisc. -/
  analytic : AnalyticOnNhd ℂ Φ (rowPolydiscC G _ r)
  /-- At real `B` the minimiser of `e^{iB}V` is defined, and `Φ` is the increment of its action. -/
  real : ∀ B ∈ rowPolydisc G _ r, ∀ V' : GField G (C.cellNum n),
    (∀ b, (V' b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • B b) * V b.1 b.2) →
      P.IsFreeDefined 𝔱 n hn Z V' ∧
        Φ B = ((P.freeAction 𝔱 n hn Z V' - P.freeAction 𝔱 n hn Z V : ℝ) : ℂ)
  /-- The derivative in the direction of a single bond which meets `Λ`. -/
  gradient : ∀ B ∈ rowPolydiscC G _ r, ∀ b ∈ C.bondsMeeting n hn Λ,
    ∀ X, (∀ b', X b' ∈ G.lieC) → (∀ b' ≠ b, X b' = 0) →
      ‖fderiv ℂ Φ B X‖ ≤ Cg * (α + ‖B‖) * ‖X b‖
  /-- The second derivative on the fields on the bonds which meet `Λ`. -/
  hessian : ∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG,
    (∀ b ∉ C.bondsMeeting n hn Λ, δ b = 0) →
      fderiv ℂ (fderiv ℂ Φ) 0 (fun b ↦ LieSpace.val (δ b)) (fun b ↦ LieSpace.val (δ b)) =
        P.freeHessian 𝔱 n hn Z m R₁ V δ

/-- **The least action near every field with small plaquettes is a holomorphic function of the
variation** (Core `prop:free-data`, "The function", from `lem:data-action`). The numbers are chosen
before the cube system; `ϱ` is a lower bound of the separation `27 M_c`. No gauge is fixed. -/
theorem SupportNumbers.exists_isFreeDataAction {L : ℕ} (s : SupportNumbers hG L) (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG) (hs : s.thresholds.Holds K) :
    ∃ ε₀ r₀ Cg ϱ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ 1 ≤ Cg ∧
    ∀ C : CubeSystem, C.L = L → ∀ (eMc : ℕ) (heMc : eMc ≤ C.mT),
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) → eMc ≤ C.eM₂ →
    ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k), 1 ≤ n →
    ∀ Z Λ : Finset (Site C.size), C.IsFreeDataRegion n hn Z Λ →
    ∀ (V : GField G (C.cellNum n)) (ε : ℝ), C.PlaqSmallOn n hn Z ε V → ε ≤ ε₀ →
    ∃ Φ, (K.cubeTestParams hr hG C eMc heMc).IsFreeDataAction 𝔱 n hn Z Λ s.m₁ s.R₁ V
      (s.B₃ * ε) r₀ Cg Φ := by
  obtain ⟨εₛ, R, Cg, ϱ, hεₛ, hR, hC, H⟩ := s.exists_isDataAction_freeSeq hL hk hs
  -- the bound on the plaquettes at which the minimiser is defined
  let τ := min (min K.a₁v s.aV1) (K.a₀v / s.B₃)
  have hτ : 0 < τ := lt_min (lt_min K.a₁v_pos s.aV1_pos) (div_pos K.a₀v_pos s.B₃_pos)
  refine ⟨min εₛ (τ / 2), min R (τ / 8), Cg, ϱ, lt_min hεₛ (by positivity),
    lt_min hR (by positivity), hC, ?_⟩
  intro C hCL eMc heMc hMc hϱ hM₂ 𝔱 n hn h1 Z Λ h V ε hV hε
  subst L
  obtain ⟨hε₁, hε₂⟩ := le_min_iff.1 hε
  let P := K.cubeTestParams hr hG C eMc heMc
  let D := P.freeSeq n hn Z
  have hMK : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans hMc
  have hΩ : D.Ω (n + 1) = ∅ := P.freeSeq_Ω_succ n hn Z
  have hnear := h.siteNbhd_subset_freeSeq_Ω P hL hM₂
    ((Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMK)
  -- the bonds which meet the box meet `Ω_n`
  have hmeet (b) (hb : b ∈ C.bondsMeeting n hn Λ) : b ∈ C.bondsMeeting n hn (D.Ω n) :=
    Scales.bondsMeeting_mono ((subset_siteNbhd _ _).trans hnear) hb
  have hlayer (b) (hb : b ∈ C.bondsMeeting n hn Λ) : b ∈ D.layerBonds n hn := by
    refine D.mem_layerBonds.2 ⟨Scales.mem_bondsMeeting.1 (hmeet b hb), ?_, ?_⟩ <;>
    · rw [hΩ]
      exact Finset.notMem_empty _
  obtain ⟨φ, hφ, hexp⟩ := H C rfl eMc heMc hMc hϱ hM₂ 𝔱 n hn Z Λ h V ε hV hε₁
  let W := Site.cast D.size_eq_N0 '' (Z : Set (Site C.size))
  let Ψ := RetainedVariational.dataAction (S := D.toSeqDom) W (P.freeConfig 𝔱 n hn Z V) φ
  let ℓ := D.straightRows (N := N) n hn
  have hle {B : Fin 4 × Site (C.cellNum n) → Mat} (hB : B ∈ rowPolydiscC G _ (min R (τ / 8))) :
      B ∈ rowPolydiscC G _ R :=
    ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  have h0 : (0 : LBond D.toSeqDom → Mat) ∈ rowPolydiscC G _ R :=
    ⟨fun _ ↦ Submodule.zero_mem (G.lieCSubmodule hG), by rw [norm_zero]; exact hR.le⟩
  refine ⟨Ψ ∘ ℓ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg Ψ (map_zero ℓ)).trans hφ.zero
  · exact fun B hB ↦
      (hφ.analytic _ (straightRows_mem_rowPolydiscC hG (hle hB))).comp (ℓ.analyticAt B)
  · intro B hB V' hV'
    have hsmall : C.PlaqSmallOn n hn Z τ V' :=
      (hV.of_expU ⟨hB.1, hB.2.trans (min_le_right _ _)⟩ hV').mono (by linarith)
    obtain ⟨hd', -, hmin'⟩ := s.supportedMinimalField_freeSupported (𝔱 := 𝔱) hL hk hs heMc hMc hM₂ h
      hsmall ((min_le_left _ _).trans (min_le_left _ _))
      ((le_div_iff₀' s.B₃_pos).1 (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨hd', ((hφ.real _ (straightRows_mem_rowPolydisc ⟨hB.1, hB.2.trans (min_le_left _ _)⟩)).2
      (P.freeSupported 𝔱 n hn Z V')
      ((retainedBackgroundMovedData_straightRows hr hΩ hV').symm ▸ hmin')).trans ?_⟩
    rw [CubeTestParams.freeConfig, support_config_restrict]
    exact congrArg₂ (fun x y : ℝ ↦ ((x - y : ℝ) : ℂ))
      (SupportField.supportAction_toSupported D.toSeqDom D.size_eq_N0 _)
      (SupportField.supportAction_toSupported D.toSeqDom D.size_eq_N0 _)
  · exact fun B hB b hb X hX hXb ↦ hφ.norm_fderiv_comp_straightRows_le (zero_le_one.trans hC) h1 hΩ
      (hle hB) (hlayer b hb) hX hXb
  · intro δ hδ
    refine (hexp n _ (s.isDataActionDirection_freeSeq (hr := hr) hL hs heMc hMc hM₂ h h1 hδ)
      fun c hc ↦ absurd (D.scale_le_of_Ω_succ hΩ c) (by omega)).fderiv_fderiv_comp_straightRows
      (hφ.analytic _ h0).contDiffAt hΩ fun b hb ↦ hδ b fun h' ↦ hb (hmeet b h')

end CoreLean.WilsonLoop
