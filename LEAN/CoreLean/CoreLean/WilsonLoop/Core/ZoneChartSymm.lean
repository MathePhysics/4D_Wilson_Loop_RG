module

public import CoreLean.WilsonLoop.Core.PositiveSymmConfig
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance
public import CoreLean.WilsonLoop.Core.ZoneChartMinimiser

/-!
# The configurations of the chart at moved data

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, (P) and (Perm): for a translation or a permutation `h` of the coordinates of `T^{(n+1)}` and real data `B` near `0` the configuration `e^{ia₀ℋ(hB)}` of the chart lies in the orbit of `h_* e^{ia₀ℋ(B)}`
under the gauge transformations with values in `G`. Both are in the orbits of the minimal configurations of the torus, which are covariant (`torusMovedMinimiser_latticeSymm`).

* `zoneConfig`: the configuration of the chart at the data `B` on the lattice of the torus.
* `eventually_zoneConfig_latticeSymm`: the orbit of the configuration at the moved data.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  RetainedSmallField _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D : DomainSeq S e' he' R'}

/-- **The configuration `e^{ia₀ℋ(B)}` of the chart at the real data `B`**, on the lattice of the torus. -/
def zoneConfig {Q : PairSetting hG D.toSeqDom} (c : ZoneChart D.toSeqDom Q univ (n + 1) hn) (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) : Config N S.size :=
  (zoneE c (dataL hG _ (zoneField _ Q hn (D.cellNum_eq_nn hn).symm B))).cast D.size_eq_N0.symm

omit [NeZero N] in
/-- A configuration whose cast is a gauge transform of `E` is a gauge transform of the cast of `E`. -/
theorem exists_eq_gauge_cast {a b : ℕ} (h : a = b) {T : Config N a} {E : Config N b} {w : Site b → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) (hT : T.cast h = E.gauge w) :
    ∃ v : Site a → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, v x ∈ G.carrier) ∧ T = (E.cast h.symm).gauge v := by
  subst h
  exact ⟨w, hw, hT⟩

variable [CompactSpace G.carrier] {L : ℕ} {r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r L} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The configuration of the chart at the moved data lies in the orbit of the moved configuration** (Core, the proof of `lem:cell-energy`, (P) and (Perm)): for a symmetry `h` of `T^{(n+1)}` which keeps the orientations and real data `B` near `0`,
`e^{ia₀ℋ(hB)} = (h_* e^{ia₀ℋ(B)})^w` with a gauge transformation `w` with values in `G`, and `e^{ia₀ℋ(B)}` has its values in `G`. -/
theorem eventually_zoneConfig_latticeSymm (H : K.IsMinimalOrbit hr hG) (hK : K.Fits (DomainSeq.torus S e he R (n + 1) hn)) (hR : 27 ≤ R) (hLe : S.L ≤ S.L ^ e) (R₀ : SeqDom) (hR₀ : S.L = R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (Q : PairSetting hG D.toSeqDom) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ e') (c : ZoneChart D.toSeqDom Q univ (n + 1) hn) (h : LatticeSymm (S.cellNum (n + 1))) (hs : ∀ μ, h.sign μ = true) :
    ∀ᶠ B in 𝓝 (0 : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG), LatticeKappa.IsGField G (zoneConfig c B) ∧ ∃ w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      zoneConfig c (h.fieldEquiv (LieSpace hG) B) = (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h)⁻¹.bond (zoneConfig c B)).gauge w := by
  have h1 := eventually_torusMovedMinimiser_eq_gauge_zoneE H hK hR hLe R₀ hR₀ P₀ hP₀ Q hSame hϱ hM c
  have hcont : Tendsto (h.fieldEquiv (LieSpace hG)) (𝓝 0) (𝓝 0) := by
    simpa using (h.fieldEquiv (LieSpace hG)).continuous.tendsto 0
  have hRM : 2 * S.L ≤ R * S.L ^ e := Nat.mul_le_mul ((by norm_num : 2 ≤ 27).trans hR) hLe
  filter_upwards [h1, hcont.eventually h1] with B hB hB'
  obtain ⟨w₁, hw₁, e₁⟩ := hB
  obtain ⟨w₂, hw₂, e₂⟩ := hB'
  obtain ⟨v₁, hv₁, f₁⟩ := exists_eq_gauge_cast D.size_eq_N0 hw₁ e₁
  obtain ⟨v₂, hv₂, f₂⟩ := exists_eq_gauge_cast D.size_eq_N0 hw₂ e₂
  obtain ⟨u, -, hu⟩ := torusMovedMinimiser_latticeSymm hRM (H.minimalOrbit_univ hK) K.a₁v_pos.le h B
  have hs' : ∀ μ, ((S.cells (n + 1) hn).liftSymm h).sign μ = true := hs
  -- the configurations of the chart from the minimal configurations
  have g₁ : zoneConfig c B = (torusMovedMinimiser hr hG S e he R K.a₀v K.a₁v n hn B).gauge fun x ↦ (v₁ x)⁻¹ := by
    rw [f₁, _root_.CoreLean.RelativeAverage.gauge_gauge_inv]
    rfl
  have g₂ : zoneConfig c (h.fieldEquiv (LieSpace hG) B) = (torusMovedMinimiser hr hG S e he R K.a₀v K.a₁v n hn (h.fieldEquiv (LieSpace hG) B)).gauge fun x ↦ (v₂ x)⁻¹ := by
    rw [f₂, _root_.CoreLean.RelativeAverage.gauge_gauge_inv]
    rfl
  refine ⟨?_, fun x ↦ (v₂ x)⁻¹ * ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) * v₁ (((S.cells (n + 1) hn).liftSymm h).invSite x)), fun x ↦ G.carrier.mul_mem (G.carrier.inv_mem (hv₂ x)) (G.carrier.mul_mem (u x).2 (hv₁ _)), ?_⟩
  · rw [g₁, torusMovedMinimiser_eq]
    exact fun μ x ↦ G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hv₁ x)) (Subtype.prop _)) (G.carrier.inv_mem (G.carrier.inv_mem (hv₁ _)))
  · rw [g₂, hu, g₁, LatticeSymm.act_inv_gauge_of_sign hs', gauge_gauge, gauge_gauge]
    congr 1
    funext x
    group

end CoreLean.WilsonLoop

end
