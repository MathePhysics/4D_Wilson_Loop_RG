module

public import CoreLean.RetainedCriticalRegularDomain
public import CoreLean.RetainedAxialRepresentative

@[expose] public section

/-! Top mean-transport normalization with the prescribed coarse gauge. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages MultiscaleAverages RelativeAverage LatticePaths
  RetainedGauge RetainedInteriorParentChain RetainedChainTransport AxialReference BlockPaths
  BlockHolonomies LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

private theorem critical_regular_gauge_on_level (S : SeqDom) (t : ℕ) (ht : t ≤ S.k)
    (v F : ∀ j, Level[S, j] → GLN)
    (hCentre : ∀ j < t, ∀ y : Level[S, j + 1], F j (up (hS S) S.mT S.k j y) = 1) :
    let g := Axial.rep t (parent S) v (fun _ _ => 1) F
    ∀ j ≤ t, ∀ y : Level[S, j], g 0 (SFCov.ups (hS S) S.mT S.k j y) = g j y := by
  intro g j
  induction j with
  | zero => exact fun _ _ => rfl
  | succ j ih =>
    intro hj y
    have hjt : j < t := hj
    have hjk : j < S.k := hjt.trans_le ht
    rw [SFCov.ups, ih (Nat.le_of_succ_le hj)]
    change Axial.rep t (parent S) v (fun _ _ => 1) F j (up (hS S) S.mT S.k j y) =
      Axial.rep t (parent S) v (fun _ _ => 1) F (j + 1) y
    have hp : parent S j (up (hS S) S.mT S.k j y) = y := by
      simpa only [ofs_zero] using parent_of_child S hjk y 0 (AxialReference.inM_zero (hS S))
    rw [Axial.rep_of_lt hjt, hCentre j hjt y, hp, _root_.inv_one, one_mul, mul_one]

/-- The actual mean-transport recursion realizes the prescribed coarse
gauge and gives unit transports on every block where the chosen lower
transport is the physical mean. -/
theorem critical_regular_top_mean_normalisation {G : GaugeGroup N} (S : SeqDom)
    (U : Cfg[S]) (t : ℕ) (ht : t ≤ S.k) (v F : ∀ j, Level[S, j] → GLN)
    (hv : ∀ j y, v j y ∈ G.carrier) (hF : ∀ j y, F j y ∈ G.carrier)
    (hCentre : ∀ j < t, ∀ y : Level[S, j + 1], F j (up (hS S) S.mT S.k j y) = 1) :
    let w := Axial.rep t (parent S) v (fun _ _ => 1) F 0
    (∀ x, w x ∈ G.carrier) ∧ averaged S (U.gauge w) t = (averaged S U t).gauge (v t) ∧
      ∀ j < t, ∀ (y : Level[S, j + 1]) (p : Pts (hS S)),
        let z := up (hS S) S.mT S.k j y
        let x := ofs z (offP (hS S) p)
        F j x = trans (averaged S U j) z (hS S) p →
        (∀ i, ‖expsG (averaged S U j) z (hS S) p i‖ ≤ 1 / 512) →
        trans (averaged S (U.gauge w) j) z (hS S) p = 1 := by
  intro w
  let g := Axial.rep t (parent S) v (fun _ _ => 1) F
  have hw (x : Fine[S]) : w x ∈ G.carrier :=
    Axial.rep_mem G.carrier hv (fun _ _ => G.carrier.one_mem) hF 0 x
  have hLevel (j : ℕ) (hj : j ≤ t) (y : Level[S, j]) :
      w (SFCov.ups (hS S) S.mT S.k j y) = g j y :=
    critical_regular_gauge_on_level S t ht v F hCentre j hj y
  have hGauge (j : ℕ) (hj : j ≤ t) :
      averaged S (U.gauge w) j = (averaged S U j).gauge (g j) := by
    have h := SFCov.Mpow_gauge (hS S) S.mT S.k U w j (hj.trans ht)
    have hg : (w ∘ SFCov.ups (hS S) S.mT S.k j) = g j := funext (hLevel j hj)
    rw [hg] at h
    exact h
  refine ⟨hw, ?_, ?_⟩
  · rw [hGauge t le_rfl]
    have hg : g t = v t := by
      funext y
      exact Axial.rep_of_ge (p := parent S) (top := v) (a := fun _ _ => (1 : GLN))
        (b := F) (show t ≤ t from le_rfl) y
    rw [hg]
  · intro j hj y p z x hfx hExps
    have hjk : j < S.k := hj.trans_le ht
    have hp : parent S j x = y := parent_of_child S hjk y _ (offP_inM _ p)
    have hParent : parent S j z = y := by
      simpa only [ofs_zero] using parent_of_child S hjk y 0 (AxialReference.inM_zero (hS S))
    have hg : g j z = g (j + 1) y := by
      change Axial.rep t (parent S) v (fun _ _ => 1) F j z = _
      rw [Axial.rep_of_lt hj, hParent, hCentre j hj y, _root_.inv_one, one_mul, mul_one]
    have hgG : g j z ∈ G.carrier := (hLevel j hj.le z) ▸ hw _
    have hTransport := blockTransport_unitary_covariant .mean (averaged S U j) (g j) z (hS S) p
      (G.unitary _ hgG) (fun _ => hExps)
    change trans ((averaged S U j).gauge (g j)) z (hS S) p =
      g j z * trans (averaged S U j) z (hS S) p * (g j x)⁻¹ at hTransport
    rw [hGauge j hj.le, hTransport]
    change g j z * trans (averaged S U j) z (hS S) p * (g j x)⁻¹ = 1
    rw [hg, ← hfx, ← hp]
    exact Axial.rep_axial (p := parent S) (top := v) (a := fun _ _ => (1 : GLN)) (b := F) hj x

/-- Build the top-normalized gauge using physical mean transports
throughout the observation region and identity transports elsewhere. -/
theorem critical_regular_observation_axial_gauge {G : GaugeGroup N} (S : SeqDom)
    (U : Cfg[S]) (t : ℕ) (ht : t ≤ S.k) (v : ∀ j, Level[S, j] → GLN)
    (hv : ∀ j y, v j y ∈ G.carrier) (inside : ∀ j, Level[S, j] → Prop)
    (hReal : ∀ j < t, ∀ x : Level[S, j], inside j x → transportFromParent S .mean U j x ∈ G.carrier)
    (hMean : ∀ j < t, ∀ (y : Level[S, j + 1]) (p : Pts (hS S)),
      let z := up (hS S) S.mT S.k j y
      inside j (ofs z (offP (hS S) p)) →
        ∀ i, ‖expsG (averaged S U j) z (hS S) p i‖ ≤ 1 / 512) :
    ∃ w : Fine[S] → GLN, (∀ x, w x ∈ G.carrier) ∧
      averaged S (U.gauge w) t = (averaged S U t).gauge (v t) ∧
      ∀ j < t, ∀ (y : Level[S, j + 1]) (p : Pts (hS S)),
        let z := up (hS S) S.mT S.k j y
        inside j (ofs z (offP (hS S) p)) → trans (averaged S (U.gauge w) j) z (hS S) p = 1 := by
  classical
  let F (j : ℕ) (x : Level[S, j]) : GLN :=
    if j < t ∧ inside j x then transportFromParent S .mean U j x else 1
  have hF (j : ℕ) (x : Level[S, j]) : F j x ∈ G.carrier := by
    unfold F
    split_ifs with h
    · exact hReal j h.1 x h.2
    · exact G.carrier.one_mem
  have hCentre (j : ℕ) (hj : j < t) (y : Level[S, j + 1]) : F j (up (hS S) S.mT S.k j y) = 1 := by
    unfold F
    split_ifs with h
    · have hjk := hj.trans_le ht
      have hp : parent S j (up (hS S) S.mT S.k j y) = y := by
        simpa only [ofs_zero] using parent_of_child S hjk y 0 (AxialReference.inM_zero _)
      have hc : parentCoordinate S j (up (hS S) S.mT S.k j y) = ctr (hS S) := by
        simpa only [offP_ctr, ofs_zero] using parentCoordinate_child S hjk y (ctr (hS S))
      simp only [transportFromParent, hp, hc, blockTransport_at_centre]
    · rfl
  obtain ⟨hw, hTop, hNorm⟩ := critical_regular_top_mean_normalisation S U t ht v F hv hF hCentre
  refine ⟨_, hw, hTop, ?_⟩
  intro j hj y p z hx
  have hjk := hj.trans_le ht
  have hEdge : F j (ofs z (offP (hS S) p)) = trans (averaged S U j) z (hS S) p := by
    have hMask : j < t ∧ inside j (ofs z (offP (hS S) p)) := ⟨hj, hx⟩
    simp only [F, ite_eq_left hMask, transportFromParent,
      show parent S j (ofs z (offP (hS S) p)) = y from parent_of_child S hjk y _ (offP_inM _ _),
      show parentCoordinate S j (ofs z (offP (hS S) p)) = p from parentCoordinate_child S hjk y p]
    rfl
  exact hNorm j hj y p hEdge (hMean j hj y p hx)

/-- A lower observation block with small plaquettes has its
group-valued mean transports in the covariance chart. -/
theorem critical_regular_local_mean_transports (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {n : ℕ} [NeZero n], 4 * h + 2 ≤ n →
    ∀ (V : Config N n) (y : Site n) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ i x, Bm y h x → Bm y h (x + unit _ i) → V i x ∈ G.carrier) →
      PlaqBoundHS V (RegB y h) α →
      ∀ p : Pts h, trans V y h p ∈ G.carrier ∧ ∀ i, ‖expsG V y h p i‖ ≤ 1 / 512 := by
  obtain ⟨r, hr, hGroup, _⟩ := G_radius G hGc
  let K := Real.sqrt N * (6 * (h : ℝ)^2)
  let R := min r (1 / 1024)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let c := R / (1 + K)
  refine ⟨c, div_pos (lt_min hr (by norm_num)) (by positivity), ?_⟩
  intro n _ hn V y α hα hSmall hLinks hP p
  classical
    let W : Config N n := fun i x => if Bm y h x ∧ Bm y h (x + unit _ i) then V i x else 1
  have hW : IsGField G W := by
    intro i x
    unfold W
    split_ifs with hx
    · exact hLinks i x hx.1 hx.2
    · exact G.carrier.one_mem
  have hAgree (i : Fin 4) (x : Site n) (hx : Bm y h x) (hx' : Bm y h (x + unit _ i)) :
      V i x = W i x := (ite_eq_left (show Bm y h x ∧ Bm y h (x + unit _ i) from ⟨hx, hx'⟩)).symm
  have hBlock (x : Site n) (hx : x ∈ RegB y h) : Bm y h x := by
    obtain ⟨v, hv, rfl⟩ := hx
    have hBounds (i : Fin 4) : -(h : ℤ) ≤ v i ∧ v i ≤ (n : ℤ) - 1 - h := by
      have hBounds := hv i
      have hn' : ((4 * h + 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
      exact ⟨hBounds.1, hBounds.2.trans (by omega)⟩
    change InM h (rep y h (ofs y v))
    rwa [rep_ofs y h hBounds]
  have hWP : PlaqBoundHS W (RegB y h) α := by
    intro i k x hx
    have hCross : x + unit _ k + unit _ i ∈ RegB y h := by
      rw [add_right_comm]
      exact hx.2.2.2
    have hEq := SmallPlaquettes.plaq_congr V W i k x
      (hAgree i x (hBlock _ hx.1) (hBlock _ hx.2.1))
      (hAgree k _ (hBlock _ hx.2.1) (hBlock _ hx.2.2.2))
      (hAgree i _ (hBlock _ hx.2.2.1) (hBlock _ hCross))
      (hAgree k x (hBlock _ hx.1) (hBlock _ hx.2.2.1))
    rw [← hEq]
    exact hP i k x hx
  have hKα : K * α ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + K)).1 hSmall
    nlinarith only [h, hα]
  have hQ (i : Fin (nG h p)) : ‖(quotG W y h p i : Mat) - 1‖ ≤ R := by
    obtain ⟨m, hm, hRed⟩ :=
      (block_holonomies_ii_paths y hWP p (enumG h p i) (firstG h p)).2.1
    have hHol := (block_holonomies_i hW.gauge hRed).2
    rw [LatticePaths.hol_append, RegularAverages.rv, Transports.hol_rev] at hHol
    change ‖(quotG W y h p i : Mat) - 1‖ ≤ Real.sqrt N * ((m : ℝ) * α) at hHol
    have hm' : (m : ℝ) ≤ 6 * (h : ℝ)^2 := by exact_mod_cast hm
    exact (hHol.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' hα)
      (Real.sqrt_nonneg _)).trans_eq (by dsimp [K]; ring))).trans hKα
  have hMean : trans W y h p ∈ G.carrier :=
    hGroup hW fun i => (hQ i).trans (min_le_left _ _)
  have hExp (i : Fin (nG h p)) : ‖expsG W y h p i‖ ≤ 1 / 512 := by
    have hSmallQ := (hQ i).trans (min_le_right _ _ : R ≤ 1 / 1024)
    change ‖(1 / Complex.I : ℂ) • LogM (quotG W y h p i : Mat)‖ ≤ 1 / 512
    rw [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
    exact (RegularAverages.norm_LogM_le (hSmallQ.trans (by norm_num))).trans
      (by linarith only [hSmallQ])
  rw [RelativeAverage.trans_local hn hAgree p]
  refine ⟨hMean, fun i => ?_⟩
  rw [expsG_local hn hAgree]
  exact hExp i

/-- Local plaquette bounds on the actual lower averages are sufficient
to construct the observation gauge. -/
theorem critical_regular_axial_gauge_from_block_plaquettes (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (S : SeqDom), hS S = h → ∀ (U : Cfg[S]) (t : ℕ), t ≤ S.k →
    ∀ (v : ∀ j, Level[S, j] → GLN), (∀ j y, v j y ∈ G.carrier) →
    ∀ (inside : ∀ j, Level[S, j] → Prop) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ j < t, ∀ x : Level[S, j], inside j x →
        let z := up (hS S) S.mT S.k j (parent S j x)
        (∀ i y, Bm z (hS S) y → Bm z (hS S) (y + unit _ i) → averaged S U j i y ∈ G.carrier) ∧
        PlaqBoundHS (averaged S U j) (RegB z (hS S)) α) →
      ∃ w : Fine[S] → GLN, (∀ x, w x ∈ G.carrier) ∧
        averaged S (U.gauge w) t = (averaged S U t).gauge (v t) ∧
        ∀ j < t, ∀ (y : Level[S, j + 1]) (p : Pts (hS S)),
          let z := up (hS S) S.mT S.k j y
          inside j (ofs z (offP (hS S) p)) → trans (averaged S (U.gauge w) j) z (hS S) p = 1 := by
  obtain ⟨c, hc, hTransport⟩ := critical_regular_local_mean_transports G hGc h
  refine ⟨c, hc, ?_⟩
  intro S hWidth U t ht v hv inside α hα hSmall hData
  have hBlock (j : ℕ) (hj : j < t) (x : Level[S, j]) (hx : inside j x) (p : Pts (hS S)) :
      let z := up (hS S) S.mT S.k j (parent S j x)
      trans (averaged S U j) z (hS S) p ∈ G.carrier ∧
        ∀ i, ‖expsG (averaged S U j) z (hS S) p i‖ ≤ 1 / 512 := by
    intro z
    obtain ⟨hLinks, hP⟩ := hData j hj x hx
    have hn := RetainedInteriorAveragesStep.level_size S (hj.trans_le ht)
    subst h
    exact hTransport (by omega : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
      (averaged S U j) z α hα hSmall hLinks hP p
  refine critical_regular_observation_axial_gauge S U t ht v hv inside ?_ ?_
  · intro j hj x hx
    exact (hBlock j hj x hx (parentCoordinate S j x)).1
  · intro j hj y p z hx
    let x := ofs z (offP (hS S) p)
    have hp : parent S j x = y := parent_of_child S (hj.trans_le ht) y _ (offP_inM _ p)
    have h := (hBlock j hj x hx p).2
    rwa [hp] at h

end

end CoreLean.RetainedVariational
