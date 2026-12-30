module

public import CoreLean.WilsonLoop.Core.MinimalTermCovariance
public import CoreLean.WilsonLoop.Core.PairSettingNumbers
public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.Core.ZoneChartSymm

/-!
# The terms of a regular family at moved data

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, (P) and (Perm): near the trivial data the term of the moved domain and point at the configuration `e^{ia₀ℋ(hB)}` of the chart is the term of the domain and the point at `e^{ia₀ℋ(B)}`,
for the translations by the vectors of the grid and the permutations of the coordinates.

* `eventually_ofCurrent_act_zoneConfig_mem_pairSpace`: the pair of the moved configuration lies in the space of pairs.
* `RegularFamily.IsRegular.eventually_zoneConfig_translate`, `RegularFamily.IsRegular.eventually_zoneConfig_coordPerm`: the terms at the moved data.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem} {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- The torus sequence of a cube system in which the spaces of pairs are formed. -/
abbrev CubeSystem.pairSeq (C : CubeSystem) : DomainSeq C.toScales C.eM C.eM_le_mT 1 := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The configuration of the chart is the exponential of the field of the chart. -/
theorem zoneConfig_eq_expMul (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) (B : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG) :
    zoneConfig (D := C.pairSeq) c B = expMul (C.spacing 0 : ℂ) (zoneForm c (dataL P.setting.hG _ (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B))) 1 := by
  obtain ⟨b, hb⟩ : ∃ b, b = dataL P.setting.hG _ (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Form1 N (SequenceAverages.N0 C.seqDom), F = zoneH c b := ⟨_, rfl⟩
  have hE : (zoneE c b : Config N (SequenceAverages.N0 C.seqDom)) = expMul (C.spacing 0 : ℂ) F 1 := by
    rw [hF, ← aC_zoneT P hn]
    exact zoneE_eq_expMul c b
  change (zoneE c (dataL P.setting.hG _ (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B))).cast C.size_eq_N0.symm = _
  rw [← hb, hE, expMul_cast, Config.cast_one, hF]
  rfl

/-- **The pair of the moved configuration of the chart lies in the space of pairs** near the trivial data, for a symmetry which keeps the orientations. -/
theorem eventually_ofCurrent_act_zoneConfig_mem_pairSpace (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) {g : LatticeSymm C.size} (hg : ∀ μ, g.sign μ = true) {j : ℕ} (hj : j ≤ C.k)
    (Y : Finset (Site C.size)) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG), PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG Y (AverageHolo.act g⁻¹.bond (zoneConfig (D := C.pairSeq) c B)) ∈ pairSpace P j Y α₀ α₁ α₀ := by
  have hr : 0 < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair := C_d_mul_cubeEps_pos P.setting.pair
  obtain ⟨F, hF⟩ : ∃ F : (Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG) → Form1 N C.size, F = fun B ↦ zoneForm c (dataL P.setting.hG _ (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B)) := ⟨_, rfl⟩
  -- the field of the chart tends to `0`
  have hlim : Tendsto F (𝓝 0) (𝓝 0) := by
    have h := ((zoneH_analyticAt c (B := dataL P.setting.hG _ 0) (by simpa using hr) fun _ ↦ Subtype.mem _).continuousAt.comp (dataL P.setting.hG _).continuous.continuousAt).tendsto
    have h0 : zoneH c (dataL P.setting.hG _ 0) = 0 := by rw [map_zero]; exact c.move.1
    simp only [Function.comp_apply, h0] at h
    rw [hF]
    refine tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun x ↦ ?_
    simp only [zoneForm, Form1.cast_apply_eq]
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h μ) _).comp (tendsto_zoneField P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm)
  have hlim' : Tendsto (fun B ↦ (fun μ x ↦ F B (g.preBond (μ, x)).1 (g.preBond (μ, x)).2 : Form1 N C.size)) (𝓝 0) (𝓝 0) :=
    tendsto_pi_nhds.2 fun μ ↦ tendsto_pi_nhds.2 fun x ↦ tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim _) _
  have h1 : AverageHolo.act g⁻¹.bond (1 : Config N C.size) = 1 := by
    funext μ x
    rw [LatticeSymm.act_inv_of_sign hg]
    rfl
  filter_upwards [hlim'.eventually (eventually_ofCurrent_expMul_mem_pairSpace hP₀ hP hL hj Y hα₀ hα₁), eventually_norm_dataL_zoneField_lt P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm hr] with B hB hBr
  rw [zoneConfig_eq_expMul, LatticeSymm.act_inv_expMul_of_sign hg, h1]
  have h2 := hB fun μ x ↦ by
    rw [hF]
    exact zoneForm_mem_lieC c (fun b ↦ (zoneField _ P.setting.pair hn (C.pairSeq.cellNum_eq_nn hn).symm B b).2) hBr _ _
  rwa [hF] at h2

namespace RegularFamily

variable {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {α₀ α₁ E₀ κ r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r C.L} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]

/-- **The terms at translated data** (Core, the proof of `lem:cell-energy`, (P)): for a vector `u` of the grid `π_{n+1}`, the translation of the data by the site `t` of `T^{(n+1)}` at `u`, a domain `X` which fits into half the torus, and data `B` near `0`,
`𝐄(u + X, e^{ia₀ℋ(r_u B)}, r_u z) = 𝐄(X, e^{ia₀ℋ(B)}, z)`. -/
theorem IsRegular.eventually_zoneConfig_translate (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ) (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) {X : Finset (C.pi (n + 1) hn).Idx} (hX : X ∈ Cubes.domains (C.pi (n + 1) hn).num)
    (hXs : FitsHalfTorus ((C.pi (n + 1) hn).unionSites X)) {u : (C.pi (n + 1) hn).Idx} {t : (C.cells (n + 1) hn).Idx} (ht : (C.cells (n + 1) hn).centre t = (C.pi (n + 1) hn).centre u) {z z' : (C.cells (n + 1) hn).Idx}
    (hz : z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X)) (hz' : (C.cells (n + 1) hn).centre z' = (C.pi (n + 1) hn).centre u + (C.cells (n + 1) hn).centre z) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG),
      E (u +ᵥ X) (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites (u +ᵥ X)) (zoneConfig (D := C.pairSeq) c ((LatticeSymm.translation t).fieldEquiv (LieSpace P.setting.hG) B))) z' =
        E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) (zoneConfig (D := C.pairSeq) c B)) z := by
  have hl : (C.cells (n + 1) hn).liftSymm (LatticeSymm.translation t) = LatticeSymm.translation ((C.pi (n + 1) hn).centre u) := by
    rw [CubeGrid.liftSymm_translation, ht]
  have h1 := eventually_zoneConfig_latticeSymm (D := C.pairSeq) H hK hR hLe C.seqDom rfl P₀ hP₀ P.setting.pair hP P.setting.layer_ϱb.ge (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) c (LatticeSymm.translation t) fun _ ↦ rfl
  have h2 := eventually_ofCurrent_act_zoneConfig_mem_pairSpace hP₀ hP hL c (g := LatticeSymm.translation ((C.pi (n + 1) hn).centre u)) (fun _ ↦ rfl) hn ((C.pi (n + 1) hn).unionSites (u +ᵥ X)) hα₀ hα₁
  have h3 := (eventually_ofCurrent_act_zoneConfig_mem_pairSpace hP₀ hP hL c (g := 1) (fun _ ↦ rfl) hn ((C.pi (n + 1) hn).unionSites X) hα₀ hα₁)
  filter_upwards [h1, h2, h3] with B hB hB₂ hB₃
  obtain ⟨hU, w, hw, e₁⟩ := hB
  replace e₁ := e₁.trans (congrArg (fun g : LatticeSymm C.size ↦ (AverageHolo.act g⁻¹.bond (zoneConfig (D := C.pairSeq) c B)).gauge w) hl)
  have e₃ : AverageHolo.act (1 : LatticeSymm C.size)⁻¹.bond (zoneConfig (D := C.pairSeq) c B) = zoneConfig (D := C.pairSeq) c B := by
    rw [inv_one]
    exact LatticeSymm.act_one _
  replace hB₃ := Eq.mp (congrArg (fun U : Config N C.size ↦ PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) U ∈ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) e₃) hB₃
  refine (congrArg (fun U : Config N C.size ↦ E (u +ᵥ X) (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites (u +ᵥ X)) U) z') e₁).trans ?_
  exact hE.apply_gauge_translate _ P.setting.hG hU hX hXs u hz hz' hw hB₃ hB₂

/-- **The terms at permuted data** (Core, the proof of `lem:cell-energy`, (Perm)): for a permutation `σ` of the coordinates and data `B` near `0`, `𝐄(PX, e^{ia₀ℋ(PB)}, Pz) = 𝐄(X, e^{ia₀ℋ(B)}, z)`. -/
theorem IsRegular.eventually_zoneConfig_coordPerm (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₀ κ) (H : K.IsMinimalOrbit hr P.setting.hG) (hK : K.Fits (DomainSeq.torus C.toScales e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : C.L ≤ C.L ^ e)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (c : ZoneChart C.seqDom P.setting.pair univ (n + 1) hn) {X : Finset (C.pi (n + 1) hn).Idx} (hX : X ∈ Cubes.domains (C.pi (n + 1) hn).num) (σ : Equiv.Perm (Fin 4))
    {z z' : (C.cells (n + 1) hn).Idx} (hz : z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X)) (hz' : (C.cells (n + 1) hn).centre z' = (LatticeSymm.coordPerm σ).site ((C.cells (n + 1) hn).centre z))
    (hz'X : z' ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites (X.image (LatticeSymm.coordPerm σ).site))) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (C.cellNum (n + 1)) → LieSpace P.setting.hG),
      E (X.image (LatticeSymm.coordPerm σ).site) (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites (X.image (LatticeSymm.coordPerm σ).site)) (zoneConfig (D := C.pairSeq) c ((LatticeSymm.coordPerm σ).fieldEquiv (LieSpace P.setting.hG) B))) z' =
        E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) (zoneConfig (D := C.pairSeq) c B)) z := by
  have hl : (C.cells (n + 1) hn).liftSymm (LatticeSymm.coordPerm σ) = (C.pi (n + 1) hn).liftSymm (LatticeSymm.coordPerm σ) := by
    rw [LatticeSymm.coordPerm, LatticeSymm.coordPerm, CubeGrid.liftSymm_signedPerm, CubeGrid.liftSymm_signedPerm]
  have h1 := eventually_zoneConfig_latticeSymm (D := C.pairSeq) H hK hR hLe C.seqDom rfl P₀ hP₀ P.setting.pair hP P.setting.layer_ϱb.ge (P.setting.pair.two_mul_mul_pow_mc_le (by rw [C.seqDom_L]; omega)) c (LatticeSymm.coordPerm σ) fun _ ↦ rfl
  have h2 := eventually_ofCurrent_act_zoneConfig_mem_pairSpace hP₀ hP hL c (g := (C.pi (n + 1) hn).liftSymm (LatticeSymm.coordPerm σ)) (fun _ ↦ rfl) hn ((C.pi (n + 1) hn).unionSites (X.image (LatticeSymm.coordPerm σ).site)) hα₀ hα₁
  have h3 := (eventually_ofCurrent_act_zoneConfig_mem_pairSpace hP₀ hP hL c (g := 1) (fun _ ↦ rfl) hn ((C.pi (n + 1) hn).unionSites X) hα₀ hα₁)
  filter_upwards [h1, h2, h3] with B hB hB₂ hB₃
  obtain ⟨hU, w, hw, e₁⟩ := hB
  replace e₁ := e₁.trans (congrArg (fun g : LatticeSymm C.size ↦ (AverageHolo.act g⁻¹.bond (zoneConfig (D := C.pairSeq) c B)).gauge w) hl)
  have e₃ : AverageHolo.act (1 : LatticeSymm C.size)⁻¹.bond (zoneConfig (D := C.pairSeq) c B) = zoneConfig (D := C.pairSeq) c B := by
    rw [inv_one]
    exact LatticeSymm.act_one _
  replace hB₃ := Eq.mp (congrArg (fun U : Config N C.size ↦ PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) U ∈ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) e₃) hB₃
  refine (congrArg (fun U : Config N C.size ↦ E (X.image (LatticeSymm.coordPerm σ).site) (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites (X.image (LatticeSymm.coordPerm σ).site)) U) z') e₁).trans ?_
  exact hE.apply_gauge_coordPerm (Complex.ofReal_im _) P.setting.hG hU hX σ hz hz' hz'X hw hB₃ hB₂

end RegularFamily

end CoreLean.WilsonLoop

end
