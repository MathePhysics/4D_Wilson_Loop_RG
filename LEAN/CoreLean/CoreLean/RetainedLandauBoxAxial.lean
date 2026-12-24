module

public import CoreLean.RetainedLandauBoxAverages
public import CoreLean.RetainedCloseTransports

@[expose] public section

/-! Axial preparation of the extension without changing its layer data. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage
open AxialReference SFBounds PairConcrete BlockPaths LatticePaths LatticeKappa RegularAverages
open RetainedAxialRepresentative
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "FineN" => SequenceAverages.N0
local notation "Cfg[" S "]" => Config N (FineN S)
-- Compare all shortest holonomies in the one-block mean chart.
/-- Uniformly near-identity links give group-valued mean transports in the
covariance chart. -/
theorem near_one_mean_transport (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {n : ℕ} [NeZero n] (V : Config N n) (hV : IsGField G V)
      (δ : ℝ), 0 ≤ δ → δ ≤ ρ → (∀ μ x, ‖(V μ x : Mat) - 1‖ ≤ δ) →
      ∀ (y : Site n) (x : Pts h), trans V y h x ∈ G.carrier ∧
        ∀ i, ‖expsG V y h x i‖ ≤ 1 / 512 := by
  obtain ⟨rG, hrG, hGroup, -⟩ := G_radius G hGc
  let ρ := min rG (1 / 1024) / (8 * h : ℝ)
  have hHp : (0 : ℝ) < h := by exact_mod_cast hh
  refine ⟨ρ, div_pos (lt_min hrG (by norm_num)) (by positivity), ?_⟩
  intro n _ V hV δ hδ hδρ hNear y x
  have hOne : (oneC : Config N n).IsGaugeField := fun μ x => G.unitary _ G.carrier.one_mem
  have hVal (b : Bond n) : ‖(V.val b : Mat) - 1‖ ≤ δ := by
    obtain ⟨z, μ, e⟩ := b
    cases e
    · change ‖((V μ (z - unit n μ))⁻¹ : GLN).val - 1‖ ≤ δ
      rw [norm_inv_sub_one' (G.unitary _ (hV _ _))]
      exact hNear _ _
    · exact hNear _ _
  have hPath (l : List (Fin 4)) (hl : l.Perm [0, 1, 2, 3]) :
      ‖(V.hol (stair y (offP h x) l 0) : Mat) - 1‖ ≤ 4 * h * δ := by
    have h := hol_ratio hV.gauge hOne (stair y (offP h x) l 0) (fun b _ => by
      have h₁ : (oneC : Config N n).val b = 1 := by cases b with | mk z μ e => cases e <;> simp [Config.val, oneC]
      simpa only [h₁, _root_.inv_one, mul_one] using hVal b)
    rw [hol_oneC, _root_.inv_one, mul_one] at h
    have hLen := BlockHolonomies.length_stair_le y (offP_inM _ x) hl
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) hδ)
  have hHol (Γ : Ords (offP h x)) : ‖(holG V y h x Γ : Mat) - 1‖ ≤ 4 * h * δ :=
    hPath _ (ordG_perm h x Γ)
  have hBound : (8 * h : ℝ) * δ ≤ min rG (1 / 1024) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (8 * h : ℝ))).1 hδρ
  have hQ (i) : ‖(quotG V y h x i : Mat) - 1‖ ≤ (8 * h : ℝ) * δ := by
    let W := holG V y h x (enumG h x i)
    let W₀ := holG V y h x (firstG h x)
    have hW : IsU W := G.unitary _ (hV.hol_mem _)
    have hW₀ : IsU W₀ := G.unitary _ (hV.hol_mem _)
    change ‖((W * W₀⁻¹ : GLN) : Mat) - 1‖ ≤ _
    have H := norm_mul_sub_one_le (h := W₀⁻¹) hW
    rw [norm_inv_sub_one' hW₀] at H
    exact H.trans (by linarith only [hHol (enumG h x i), hHol (firstG h x)])
  refine ⟨hGroup hV (fun i => (hQ i).trans (hBound.trans (min_le_left _ _))), fun i => ?_⟩
  have hSmall : ‖(quotG V y h x i : Mat) - 1‖ ≤ 1 / 1024 := (hQ i).trans (hBound.trans (min_le_right _ _))
  change ‖(1 / Complex.I : ℂ) • LogM (quotG V y h x i : Mat)‖ ≤ 1 / 512
  rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_I, div_one, one_mul]
  exact (norm_LogM_le (hSmall.trans (by norm_num))).trans (by linarith only [hSmall])

/-- A gauge fixing the determining set does not change any layer bond. -/
theorem layerData_gauge_fixing_determining (S : SeqDom) (U : Cfg[S]) (u : Site (FineN S) → GLN)
    (hu : FixesDetermining S u) (hRM : S.L ≤ S.R * S.L ^ S.mM) :
    layerData S (U.gauge u) = layerData S U := by
  funext c
  let j := c.scale
  let y := c.val.2.1
  let μ := c.val.2.2
  let z := S.bend j y μ
  have hj : j ≤ S.k := c.property.1
  have hy : y ∈ S.TL j := c.property.2.1
  have hz : z ∈ S.TL j := S.bend_mem hy μ
  have hStep : y + SequenceIndex.step S j μ = z := (SFBounds.bend_eq_step S j y μ).symm
  have hStart : y ∉ S.Ω (j + 1) := c.property.2.2.2.1
  have hEnd : z ∉ S.Ω (j + 1) := by rw [← hStep]; exact c.property.2.2.2.2
  have hSome : y ∈ S.Ω j ∨ z ∈ S.Ω j := by rw [← hStep]; exact c.property.2.2.1
  have hEnds (x) (hx : x ∈ ({y, z} : Set (Tor (ellT S.L S.mT)))) :
      ∃ l ≤ S.k, x ∈ S.Γ l := by
    by_cases h0 : j = 0
    · refine ⟨j, hj, ?_⟩
      have hΩ : x ∈ S.Ω j := by rw [h0, S.Ω_zero]; exact Set.mem_univ _
      rcases hx with rfl | hx
      · exact ⟨⟨hΩ, hy⟩, hStart⟩
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact ⟨⟨hΩ, hz⟩, hEnd⟩
    · have hd : ‖y - z‖ ≤ sp S.L S.k j := by rw [← dist_eq_norm]; exact S.dist_bend j y μ
      rcases S.layer_bond_ends hRM (by omega) hj hy hz hd hSome hStart hEnd x hx with H | H
      · exact ⟨j, hj, H⟩
      · exact ⟨j - 1, by omega, H⟩
  have hFix (x) (hx : x ∈ ({y, z} : Set (Tor (ellT S.L S.mT)))) : u (crd S 0 x) = 1 := by
    obtain ⟨l, hl, hΓ⟩ := hEnds x hx
    have H := hu (⟨(l, x), hl, hΓ⟩ : BPt S)
    change u (SFCov.ups (hS S) S.mT S.k l (crd S l x)) = 1 at H
    rwa [ups_crd S hl hΓ.1.2] at H
  have hCoord : crd S j y + unit _ μ = crd S j z := by
    have hLoc : levelPoint S j (crd S j y + unit _ μ) = z := by
      rw [RetainedInteriorStraddling.levelPoint_step S hj, levelPoint_crd S hj hy, hStep]
    have H := congrArg (crd S j) hLoc
    rwa [RetainedInteriorStraddling.levelCoordinates S hj] at H
  have hA : averaged S (U.gauge u) j = (averaged S U j).gauge (u ∘ SFCov.ups (hS S) S.mT S.k j) :=
    SFCov.Mpow_gauge _ _ _ U u j hj
  change averaged S (U.gauge u) j μ (crd S j y) = averaged S U j μ (crd S j y)
  rw [hA, Config.gauge, Function.comp_apply, Function.comp_apply, hCoord, ups_crd S hj hy, ups_crd S hj hz,
    hFix y (Set.mem_insert _ _), hFix z (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    _root_.inv_one, one_mul, mul_one]

/-- The real near-identity layer averages of the extension meet the axial-transport
hypotheses, and the axial representative keeps the same layer bounds. -/
theorem box_axial_of_small_averages (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (S : SeqDom), hS S = h → S.L ≤ S.R * S.L ^ S.mM →
    ∀ active : ℕ, (∀ n, active < n → S.Ω n = ∅) → ∀ (W : Cfg[S]) (δ : ℝ),
    0 ≤ δ → δ ≤ ρ →
      (∀ j ≤ active, IsGField G (averaged S W j) ∧ ∀ μ y, ‖(averaged S W j μ y : Mat) - 1‖ ≤ δ) →
      ∃ u : Site (FineN S) → GLN, (∀ x, u x ∈ G.carrier) ∧
        InAxialGauge S .mean oneC (W.gauge u) ∧ ∀ c : LBond S, ‖(layerData S (W.gauge u) c : Mat) - 1‖ ≤ δ := by
  obtain ⟨ρ, hρ, hTrans⟩ := near_one_mean_transport G hGc h hh
  refine ⟨ρ, hρ, ?_⟩
  intro S hEq hRM active hEmpty W δ hδ hδρ hAvg
  subst h
  have hpActive (p : BPt S) : p.val.1 ≤ active := by
    by_contra! h
    have H := p.property.2.1.1
    rw [hEmpty _ h] at H
    exact H
  have hAxData (U : Cfg[S])
      (hU : ∀ j ≤ active, IsGField G (averaged S U j) ∧ ∀ μ y, ‖(averaged S U j μ y : Mat) - 1‖ ≤ δ) :
      AxialTransportData G S .mean U := by
    refine ⟨?_, ?_⟩
    · intro p j hj x _
      have h := hU j (hj.le.trans (hpActive p))
      exact (hTrans (averaged S U j) h.1 δ hδ hδρ h.2 _ _).1
    · intro p j hj x _ _
      have h := hU j (hj.le.trans (hpActive p))
      exact (hTrans (averaged S U j) h.1 δ hδ hδρ h.2 _ _).2
  have hId : AxialTransportData G S .mean (oneC : Cfg[S]) := hAxData oneC (fun j _ => by
    rw [averaged_oneC S j]
    exact ⟨fun _ _ => G.carrier.one_mem, fun _ _ => by simpa [oneC] using hδ⟩)
  obtain ⟨u, ⟨hu, hFix, hAx⟩, -⟩ :=
    retained_axial_representative_unique S .mean oneC W hId (hAxData W hAvg)
  refine ⟨u, hu, hAx, ?_⟩
  rw [layerData_gauge_fixing_determining S W u hFix hRM]
  intro c
  have hc : c.scale ≤ active := by
    by_contra! h
    have H := c.property.2.2.1
    change c.val.2.1 ∈ S.Ω c.scale ∨
      c.val.2.1 + step S c.scale c.val.2.2 ∈ S.Ω c.scale at H
    rw [hEmpty _ h] at H
    exact H.elim id id
  exact (hAvg c.scale hc).2 _ _

end

end CoreLean.RetainedGauge
