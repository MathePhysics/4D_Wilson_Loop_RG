module

public import CoreLean.WilsonLoop.Core.CollectedTotal
public import CoreLean.WilsonLoop.Core.SmallMinimalScales
public import CoreLean.WilsonLoop.Core.TrivialActionInvariance

@[expose] public section

/-!
# The invariance of the sums of the `𝐑`-terms

Core (`BALABAN_CORE.tex`), `lem:collected-terms`(iii). For a density of the order `n ≥ 1` let `Σ_j(U) = ∑_X 𝐑^{(j)}(X, U)` be the sums of the `𝐑`-terms of
its trivial term (`CoreTerm.rSum`). If the measure of the trivial term is invariant under the symmetries of `T^{(n)}`, and the sums `Σ_j`, `j < n`, are
invariant under the isometries of the torus at the minimal configurations of the order `j` for small data, then so is `Σ_n` at those of the order `n`
(`CoreTerm.exists_rSum_isometry`): the logarithm of the density is invariant (`CoreTerm.exists_trivialAction_isometry`), and so are the action, the sums of
the regular terms of both kinds, and the `Σ_j` with `j < n`, since a minimal configuration of the order `n` is one of the order `j` up to a gauge
transformation (`IsSmallMinimal.exists_earlier`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom RetainedGauge RetainedVariational RetainedSmallField SequenceIndex Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [CompactSpace G.carrier] in
/-- **The isometries act on gauge transforms by gauge transforms**: `r(U^w) = (rU)^{w'}`, with `w'` with values in `G` if `w` has. -/
theorem exists_isometryConfig_gauge {j : ℕ} (hj : j ≤ C.k) (r : TorusIsometry C.seqDom j) {U U₀ U' : Config N C.size} {w : Site C.size → GLN}
    (hw : ∀ x, w x ∈ G.carrier) (hU : U = U₀.gauge w) (hU' : U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0)) :
    ∃ (U₀' : Config N C.size) (w' : Site C.size → GLN), (∀ x, w' x ∈ G.carrier) ∧
      U₀'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U₀.cast C.size_eq_N0) ∧ U' = U₀'.gauge w' := by
  set h : LatticeSymm C.size :=
    ((C.cells j hj).liftSymm (TorusIsometry.cellSymm (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj))⁻¹ with hh
  have h1 : ∀ V : Config N C.size, isometryConfig C.seqDom r (V.cast C.size_eq_N0) = (AverageHolo.act h.bond V).cast C.size_eq_N0 := fun V =>
    TorusIsometry.isometryConfig_cast (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj V
  refine ⟨AverageHolo.act h.bond U₀, w ∘ h.site, fun x => hw _, (h1 U₀).symm, ?_⟩
  have h2 := config_eq_of_cast C.size_eq_N0 (hU'.trans (h1 U))
  rw [h2, hU, LatticeSymm.act_bond_gauge]

omit [CompactSpace G.carrier] in
/-- The action is invariant under the isometries of the torus. -/
theorem weightedAction_isometry {j : ℕ} (hj : j ≤ C.k) (r : TorusIsometry C.seqDom j) {U : GField G C.size} {U' : Config N C.size}
    (hU' : U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.toConfig.cast C.size_eq_N0)) :
    weightedAction (fun _ => 1) U' = weightedAction (fun _ => 1) U.toConfig := by
  set h : LatticeSymm C.size :=
    ((C.cells j hj).liftSymm (TorusIsometry.cellSymm (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj))⁻¹ with hh
  have h2 := config_eq_of_cast C.size_eq_N0
    (hU'.trans (TorusIsometry.isometryConfig_cast (D := DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) r hj U.toConfig))
  rw [show U' = (h.pullback U).toConfig from h2]
  exact ((weightedAction_one _).trans (LatticeSymm.action_pullback h U)).trans (weightedAction_one _).symm

/-- **The sums of the `𝐑`-terms are invariant under the isometries of the torus which preserve the grid of the scale** at the minimal configurations for small data (Core,
`lem:collected-terms`(iii), the step of the induction on the order `n + 1`). -/
theorem CoreTerm.exists_rSum_isometry {t : CoreTerm C G (n + 1)} {c : DensityConstants C G} {S : DensitySpaces N C} {𝔒 : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj)} {ϱ : Density C G (n + 1)}
    (h : t.label.NoLargeFields) (hϱ : ϱ.IsDensity c S) (hsec : ϱ.SecondOn c 𝔒) (ht : t.IsDensityTerm c ϱ.couplings S)
    (hw1 : t.weight = 1) (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hM₂ : c.eMc ≤ C.eM₂)
        (hκ : 0 < c.κs) (hε : 0 < c.ε (n + 1))
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {R₀ : SeqDom} {P₀ : DerivedConstants c.hG R₀.L}
    (hP₀ : P₀.Good) {Q : PairSetting c.hG C.seqDom} (hSL : C.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱb : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + C.L) * C.L ^ Q.mc ≤ C.L ^ C.eM) (hβ : Q.βd ≤ Q.P.βb) (ch : ZoneChart C.seqDom Q Set.univ (n + 1) t.label.ord_le) {ρ : ℝ} (hρ : 0 < ρ)
    (hread : t.ReadsFamily c S 𝔒 (torusMinimiser ch) (Metric.ball 0 ρ))
    (hinv : t.IsSymmetric)
    (hprev : ∀ j : Fin (n + 1), (j : ℕ) < n → n + 1 < c.collection.collectScale C (j + 1) → ∃ ε : ℝ, 0 < ε ∧
      ∀ (r : TorusIsometry C.seqDom (j + 1)) (U U' : Config N C.size), IsGridIsometry (t.label.succ_le_k j) r →
        IsSmallMinimal C.seqDom c.hG (j + 1) (t.label.succ_le_k j) c.a₀v ε (U.cast C.size_eq_N0) →
        U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0) → t.rSum c j U' = t.rSum c j U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry C.seqDom (n + 1)) (U U' : Config N C.size), IsGridIsometry t.label.ord_le r →
      IsSmallMinimal C.seqDom c.hG (n + 1) t.label.ord_le c.a₀v ε (U.cast C.size_eq_N0) →
      U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0) → t.rSum c (Fin.last n) U' = t.rSum c (Fin.last n) U := by
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := by
    have h2 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := c.eMc_add_two_le; omega) _
    omega
  obtain ⟨ε₀, hε₀, hA⟩ := CoreTerm.exists_trivialAction_isometry h hϱ hsec ht hw1 hK hM₂ hκ hε hGc
      hconn hP₀ hSL hSame hϱb hM hβ (Nat.succ_pos n) ch hρ hread hinv
  -- the small minimal configurations and their images are transforms of configurations of the family
  have hread' : ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry C.seqDom (n + 1)) (U U' : Config N C.size),
      IsSmallMinimal C.seqDom c.hG (n + 1) t.label.ord_le c.a₀v ε (U.cast C.size_eq_N0) →
      U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0) →
      (∃ v ∈ Metric.ball (0 : LBond (zoneT C.seqDom Q Set.univ (n + 1) t.label.ord_le) → G.lieCSubmodule c.hG) ρ, LatticeKappa.IsGField G (torusMinimiser ch v) ∧
        ∃ w : Site C.size → GLN, (∀ x, w x ∈ G.carrier) ∧ U = (torusMinimiser ch v).gauge w) ∧
      ∃ v ∈ Metric.ball (0 : LBond (zoneT C.seqDom Q Set.univ (n + 1) t.label.ord_le) → G.lieCSubmodule c.hG) ρ, LatticeKappa.IsGField G (torusMinimiser ch v) ∧
        ∃ w : Site C.size → GLN, (∀ x, w x ∈ G.carrier) ∧ U' = (torusMinimiser ch v).gauge w := by
    obtain ⟨δ, hδ, -, H⟩ := CoreTerm.exists_minimal_orbit (c := c) hGc hconn hP₀ hSL hSame hϱb hM hβ (Nat.succ_pos n) t.label.ord_le ch hρ
    refine ⟨min 1 (δ / 4), by positivity, fun r U U' ⟨B, hB, hBε, hU⟩ hU' => ?_⟩
    obtain ⟨V, hV, hVB⟩ := exists_blockData_eq (G := G) (m := C.cellNum (n + 1)) Q t.label.ord_le
      ((DomainSeq.cellNum_eq_nn (DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _)) t.label.ord_le).symm) (min_le_left _ _)
      (show 2 * min 1 (δ / 4) < δ by linarith only [min_le_right 1 (δ / 4), hδ]) hB hBε
    rw [← hVB] at hU
    obtain ⟨g, U₁, rfl, hUr, -⟩ := exists_pullback_of_isometry (G := G) t.label.ord_le r ((LatticeKappa.isGField_cast _).1 hU.1.1) hU'
    have hU2 := minimalField_pullback c.hr t.label.ord_le hRM c.hG c.minimiser.a₀v_pos.le c.minimiser.a₀v_le_regAvgSmallConst g hU
    obtain ⟨hb, ho⟩ := H V hV
    obtain ⟨hb', ho'⟩ := H _ (GField.pullback_mem_nearOne g hV)
    refine ⟨⟨_, hb, ho U₁ hU⟩, ⟨_, hb', ?_⟩⟩
    rw [hUr]
    exact ho' _ hU2
  obtain ⟨ε₁, hε₁, hW⟩ := hread'
  -- the numbers of the earlier scales
  have hE : ∀ j : Fin (n + 1), ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry C.seqDom (n + 1)) (U U' : Config N C.size), IsGridIsometry t.label.ord_le r →
      IsSmallMinimal C.seqDom c.hG (n + 1) t.label.ord_le c.a₀v ε (U.cast C.size_eq_N0) →
      U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0) →
      ∑ z, (ϱ.couplings.E (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ U' z =
          ∑ z, (ϱ.couplings.E (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ U z ∧
        ∑ z, (ϱ.couplings.Ec (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ U' z =
          ∑ z, (ϱ.couplings.Ec (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ U z ∧
        ((j : ℕ) < n → n + 1 < c.collection.collectScale C (j + 1) → t.rSum c j U' = t.rSum c j U) := by
    intro j
    obtain ⟨e₁, he₁, h₁⟩ := hϱ.regular_sum (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt
    obtain ⟨e₂, he₂, h₂⟩ := hsec.sum (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt
    obtain ⟨e₃, he₃, h₃⟩ : ∃ e : ℝ, 0 < e ∧ ((j : ℕ) < n → n + 1 < c.collection.collectScale C (j + 1) →
        ∀ (r : TorusIsometry C.seqDom (j + 1)) (U U' : Config N C.size), IsGridIsometry (t.label.succ_le_k j) r →
        IsSmallMinimal C.seqDom c.hG (j + 1) (t.label.succ_le_k j) c.a₀v e (U.cast C.size_eq_N0) →
        U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0) → t.rSum c j U' = t.rSum c j U) := by
      by_cases hj : (j : ℕ) < n ∧ n + 1 < c.collection.collectScale C (j + 1)
      · obtain ⟨e, he, h3⟩ := hprev j hj.1 hj.2
        exact ⟨e, he, fun _ _ => h3⟩
      · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    obtain ⟨ε', hε', H⟩ := IsSmallMinimal.exists_earlier G c.hG hGc hconn R₀ P₀ hP₀ C.seqDom Q hSL hSame hϱb hM hβ (Nat.succ_pos j) j.isLt
      (t.label.succ_le_k j) t.label.ord_le c.minimiser.a₀v_pos (lt_min (lt_min he₁ he₂) he₃)
    refine ⟨min ε' ε₁, lt_min hε' hε₁, fun r U U' hr hU hU' => ?_⟩
    obtain ⟨⟨v, hv, hWv, w, hw, hUw⟩, v', hv', hWv', w', hw', hUw'⟩ := hW r U U' (hU.mono (min_le_right _ _)) hU'
    -- the minimal configuration of the order `j + 1`
    obtain ⟨U₀, u, hu, hU₀, hUu⟩ := H _ (hU.mono (min_le_left _ _))
    obtain ⟨F, hF⟩ : ∃ F : Config N C.size, F.cast C.size_eq_N0 = U₀ := ⟨U₀.cast C.size_eq_N0.symm, Config.cast_cast C.size_eq_N0.symm C.size_eq_N0 U₀⟩
    obtain ⟨u₁, hu₁, hUF⟩ : ∃ u₁ : Site C.size → GLN, (∀ x, u₁ x ∈ G.carrier) ∧ U = F.gauge u₁ := by
      refine ⟨fun x => u (x.cast C.size_eq_N0), fun x => hu _, ?_⟩
      have h4 := config_eq_gauge_of_cast C.size_eq_N0 hUu
      rw [← hF, show (F.cast C.size_eq_N0).cast C.size_eq_N0.symm = F from Config.cast_cast C.size_eq_N0 C.size_eq_N0.symm F] at h4
      exact h4
    obtain ⟨F', u₂, hu₂, hF', hUF'⟩ := exists_isometryConfig_gauge (G := G) t.label.ord_le r hu₁ hUF hU'
    -- `F = W(v)^{w₁}`, `F' = W(v')^{w₂}`
    have hback : ∀ {X Y : Config N C.size} {a b : Site C.size → GLN}, (∀ x, a x ∈ G.carrier) → (∀ x, b x ∈ G.carrier) → X.gauge a = Y.gauge b →
        ∃ d : Site C.size → GLN, (∀ x, d x ∈ G.carrier) ∧ X = Y.gauge d := fun {X Y a b} ha hb hXY => by
      refine ⟨fun x => (a x)⁻¹ * b x, fun x => G.carrier.mul_mem (G.carrier.inv_mem (ha x)) (hb x), funext fun μ => funext fun x => ?_⟩
      have h5 : a x * X μ x * (a (x + unit _ μ))⁻¹ = b x * Y μ x * (b (x + unit _ μ))⁻¹ := congrFun (congrFun hXY μ) x
      have h6 : X μ x = (a x)⁻¹ * (b x * Y μ x * (b (x + unit _ μ))⁻¹) * a (x + unit _ μ) := by rw [← h5]; group
      rw [h6]
      show _ = (a x)⁻¹ * b x * Y μ x * ((a (x + unit _ μ))⁻¹ * b (x + unit _ μ))⁻¹
      group
    obtain ⟨w₁, hw₁, hFW⟩ := hback hu₁ hw (hUF.symm.trans hUw)
    obtain ⟨w₂, hw₂, hFW'⟩ := hback hu₂ hw' (hUF'.symm.trans hUw')
    rw [← hF] at hU₀
    have hiso : F'.cast C.size_eq_N0 = isometryConfig C.seqDom (r.earlier (j := j + 1) j.isLt) (F.cast C.size_eq_N0) := hF'
    refine ⟨?_, ?_, fun hj1 hj2 => ?_⟩
    · have h4 := h₁ _ F F' (hU₀.mono ((min_le_left _ _).trans (min_le_left _ _))) hiso (fun X hX => by rw [hFW]; exact hread.mem_regular v hv w₁ hw₁ j X hX)
        fun X hX => by rw [hFW']; exact hread.mem_regular v' hv' w₂ hw₂ j X hX
      rw [hFW, hFW', hread.sum_E_gauge hv hw₁ hϱ j, hread.sum_E_gauge hv' hw₂ hϱ j] at h4
      rw [hUw, hUw', hread.sum_E_gauge hv hw hϱ j, hread.sum_E_gauge hv' hw' hϱ j, h4]
    · have h4 := h₂ _ F F' (hU₀.mono ((min_le_left _ _).trans (min_le_right _ _))) hiso (fun X hX => by rw [hFW]; exact hread.mem_derived v hv w₁ hw₁ j X hX)
        fun X hX => by rw [hFW']; exact hread.mem_derived v' hv' w₂ hw₂ j X hX
      rw [hFW, hFW', hread.sum_Ec_gauge hv hWv hw₁ hsec j, hread.sum_Ec_gauge hv' hWv' hw₂ hsec j] at h4
      rw [hUw, hUw', hread.sum_Ec_gauge hv hWv hw hsec j, hread.sum_Ec_gauge hv' hWv' hw' hsec j, h4]
    · have h4 := h₃ hj1 hj2 _ F F' (hr.earlier j.isLt t.label.ord_le) (hU₀.mono (min_le_right _ _)) hiso
      rw [hFW, hFW', hread.rSum_gauge hv hWv hw₁ ht j hj2, hread.rSum_gauge hv' hWv' hw₂ ht j hj2] at h4
      rw [hUw, hUw', hread.rSum_gauge hv hWv hw ht j hj2, hread.rSum_gauge hv' hWv' hw' ht j hj2, h4]
  choose e he hE using hE
  have hne : (univ : Finset (Fin (n + 1))).Nonempty := univ_nonempty
  have hlast : n + 1 < c.collection.collectScale C ((Fin.last n : Fin (n + 1)) + 1) := by
    have := c.collection.le_collectScale (C := C) ((Fin.last n : Fin (n + 1)) + 1)
    rw [Fin.val_last] at this ⊢
    omega
  refine ⟨min (min ε₀ ε₁) (univ.inf' hne e), lt_min (lt_min hε₀ hε₁) ((lt_inf'_iff _).2 fun j _ => he j), fun r U U' hr hU hU' => ?_⟩
  obtain ⟨⟨v, hv, hWv, w, hw, hUw⟩, v', hv', hWv', w', hw', hUw'⟩ := hW r U U' (hU.mono ((min_le_left _ _).trans (min_le_right _ _))) hU'
  have hE' := fun j => hE j r U U' hr (hU.mono ((min_le_right _ _).trans (inf'_le _ (mem_univ j)))) hU'
  have h1 := hA r U U' hr (hU.mono ((min_le_left _ _).trans (min_le_left _ _))) hU'
  have hGU : LatticeKappa.IsGField G U := by
    rw [hUw]
    exact fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (hw _) (hWv μ x)) (G.carrier.inv_mem (hw _))
  have hact : weightedAction (fun _ => 1) U' = weightedAction (fun _ => 1) U :=
    weightedAction_isometry (U := GField.ofConfig U hGU) t.label.ord_le r hU'
  -- the difference of the actions is the difference of the last sums
  have h2 : t.trivialAction c ϱ.couplings U' - t.trivialAction c ϱ.couplings U = t.rSum c (Fin.last n) U' - t.rSum c (Fin.last n) U := by
    rw [CoreTerm.trivialAction_eq, CoreTerm.trivialAction_eq, hact, sum_congr rfl fun j _ => by rw [(hE' j).1, (hE' j).2.1], add_sub_add_left_eq_sub,
      ← sum_sub_distrib, sum_eq_single (Fin.last n)]
    · rw [ite_eq_left hlast, ite_eq_left hlast]
    · intro j _ hj
      split_ifs with hj2
      · rw [(hE' j).2.2 (Fin.val_lt_last hj) hj2, sub_self]
      · exact sub_self _
    · exact fun h => absurd (mem_univ _) h
  have him : ∀ {X : Config N C.size} {v} {w : Site C.size → GLN}, v ∈ Metric.ball _ ρ → LatticeKappa.IsGField G (torusMinimiser ch v) →
      (∀ x, w x ∈ G.carrier) → X = (torusMinimiser ch v).gauge w → (t.rSum c (Fin.last n) X).im = 0 := fun {X v w} hv hWv hw hX => by
    rw [hX, hread.rSum_gauge hv hWv hw ht _ hlast, CoreTerm.rSum, Complex.im_sum]
    exact sum_eq_zero fun Y hY => ht.real.rTerm _ _ (Nat.succ_pos _) (Fin.last n).isLt Y _ (hread.mem_rTerm v hv _ hlast Y hY)
      (PairOn.isReal_ofCurrent c.hG (Complex.ofReal_im _) hWv)
  refine Complex.ext ?_ ((him hv' hWv' hw' hUw').trans (him hv hWv hw hUw).symm)
  have h3 := congrArg Complex.re h2
  rw [Complex.sub_re, Complex.sub_re, h1, sub_self] at h3
  exact (sub_eq_zero.1 h3.symm)

end CoreLean.WilsonLoop
