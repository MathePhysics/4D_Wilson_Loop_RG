module

public import CoreLean.RetainedMinimalOrbitCover
public import CoreLean.RetainedDataExtensionStatement
public import CoreLean.RetainedCriticalRegularVariation
public import CoreLean.RetainedVariationalDataCovariance
public import CoreLean.RetainedStraddlingRegularity

@[expose] public section

/-! The top-scale plaquettes of the critical field that are represented
by the prescribed data. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "logUnit" => fun g : Matˣ => LogM (g : Mat)

theorem criticalRegular_layer_read (S : SeqDom) (U : Cfg[S])
    {j : ℕ} (i : Fin 4) (x : Level[S, j]) (hc : IsLayerBond S (j, levelPoint S j x, i)) :
    layerConfig S (layerData S U) j i x = averaged S U j i x := by
  classical
  simp only [layerConfig, dite_eq_left hc, layerData]
  change averaged S U j i (crd S j (levelPoint S j x)) = averaged S U j i x
  rw [levelCoordinates S hc.1]

/-- Both averaging blocks of an exterior data bond read the preceding
prescribed layer when the endpoints are close to the active domain. -/
theorem critical_regular_exterior_data_bond_layer (S : SeqDom)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {n : ℕ} (hn : n < S.k)
    (x : Level[S, n + 1]) (i : Fin 4)
    (hOut : levelPoint S (n + 1) x ∉ S.Ω (n + 1))
    (hOut' : levelPoint S (n + 1) (x + unit _ i) ∉ S.Ω (n + 1))
    {y : Torus[S]} (hy : y ∈ S.Ω (n + 1))
    (hNear : dist (levelPoint S (n + 1) x) y ≤ sp S.L S.k (n + 1))
    (hNear' : dist (levelPoint S (n + 1) (x + unit _ i)) y ≤ sp S.L S.k (n + 1)) :
    let z := up (hS S) S.mT S.k n x
    ∀ p : Level[S, n], Bm z (hS S) p ∨ Bp z (hS S) i p → levelPoint S n p ∈ S.Γ n := by
  intro z
  have hj : n + 1 ≤ S.k := hn
  have hRoom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by
    have := RetainedInteriorAveragesStep.level_size S hn
    omega
  have hChild (w : Level[S, n + 1])
      (hExt : levelPoint S (n + 1) w ∉ S.Ω (n + 1))
      (hDist : dist (levelPoint S (n + 1) w) y ≤ sp S.L S.k (n + 1))
      (p : Level[S, n]) (hp : Bm (up (hS S) S.mT S.k n w) (hS S) p) :
      levelPoint S n p ∈ S.Γ n := by
    have hh := constraintExterior_child_layer S hRM hn
      (levelPoint_mem_lattice S hj w) hExt hy hDist p
    rw [levelCoordinates S hj] at hh
    exact hh hp
  intro p hp
  rcases hp with left | right
  · exact hChild x hOut hNear p left
  · exact hChild (x + unit _ i) hOut' hNear' p
      (bp_is_next_bm S hn hRoom x i p right)

theorem criticalRegular_near_data_edge (S : SeqDom) (U : Cfg[S])
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) (i : Fin 4) (x : Level[S, j])
    (hOut : levelPoint S j x ∉ S.Ω (j + 1))
    (hOut' : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1))
    {y : Torus[S]} (hy : y ∈ S.Ω j)
    (hNear : dist (levelPoint S j x) y ≤ sp S.L S.k j)
    (hNear' : dist (levelPoint S j (x + unit _ i)) y ≤ sp S.L S.k j) :
    dataAtLevel S (layerData S U) j i x = averaged S U j i x := by
  classical
  have hc (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ i) ∈ S.Ω j) :
      IsLayerBond S (j, levelPoint S j x, i) := by
    unfold SequenceIndex.IsLayerBond
    rw [← levelPoint_step S hj]
    exact ⟨hj, levelPoint_mem_lattice S hj x, hIn, hOut, hOut'⟩
  cases j with
  | zero =>
    have hIn : levelPoint S 0 x ∈ S.Ω 0 := by rw [S.Ω_zero]; trivial
    exact criticalRegular_layer_read S U i x (hc (Or.inl hIn))
  | succ n =>
    by_cases hIn : levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨
        levelPoint S (n + 1) (x + unit _ i) ∈ S.Ω (n + 1)
    · have h := criticalRegular_layer_read S U i x (hc hIn)
      simpa only [layerConfig, dataAtLevel, dite_eq_left (hc hIn)] using h
    have hn : n < S.k := hj
    have hNo : ¬ IsLayerBond S (n + 1, levelPoint S (n + 1) x, i) := by
      intro h
      apply hIn
      rw [levelPoint_step S hj]
      exact h.2.2.1
    let z := up (hS S) S.mT S.k n x
    have hSize := RetainedInteriorAveragesStep.level_size S hn
    have hRoom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
    have hBoth := critical_regular_exterior_data_bond_layer S hRM hn x i
      (not_or.mp hIn).1 (not_or.mp hIn).2 hy hNear hNear'
    have hLocal (ν : Fin 4) (p : Level[S, n])
        (hp : Bm z (hS S) p ∨ Bp z (hS S) i p)
        (hp' : Bm z (hS S) (p + unit _ ν) ∨ Bp z (hS S) i (p + unit _ ν)) :
        layerConfig S (layerData S U) n ν p = averaged S U n ν p := by
      have hp₀ := hBoth p hp
      have hp₁ := hBoth _ hp'
      apply criticalRegular_layer_read S U
      unfold SequenceIndex.IsLayerBond
      rw [← levelPoint_step S hn.le]
      exact ⟨hn.le, hp₀.1.2, Or.inl hp₀.1.1, hp₀.2, hp₁.2⟩
    change (if hc' : IsLayerBond S (n + 1, levelPoint S (n + 1) x, i) then
      layerData S U ⟨_, hc'⟩ else Mcfg (hS S) S.mT S.k (fun _ => True) logUnit n
        (layerConfig S (layerData S U) n) i x) =
      Mcfg (hS S) S.mT S.k (fun _ => True) logUnit n (averaged S U n) i x
    rw [dite_eq_right hNo, Mcfg_LogM, Mcfg_LogM]
    exact avgM_local hRoom hLocal

/-- Where a top-scale plaquette meets its domain and stays outside the
next one, the averaged field reads the actual data plaquette. -/
theorem critical_regular_averaged_data_plaquette_of_bound (S : SeqDom) (U : Cfg[S])
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (j : ℕ) (i k : Fin 4) (x : Level[S, j]) {ε : ℝ}
    (hp : IsDataPlaquette S j i k x)
    (hReg : hs ((plaq (dataAtLevel S (layerData S U) j) i k x : Mat) - 1) ≤ ε) :
    hs ((plaq (averaged S U j) i k x : Mat) - 1) ≤ ε := by
  obtain ⟨hj, hik, ⟨a, b, hIn⟩, hOut⟩ := hp
  let y := levelPoint S j (dataCorner S j i k x a b)
  have hNear (u v : Bool) :
      dist (levelPoint S j (dataCorner S j i k x u v)) y ≤ sp S.L S.k j :=
    dist_dataCorners_le S hj hik x u v a b
  have h := criticalRegular_near_data_edge S U hRM hj
  have h00 : levelPoint S j x ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut false false
  have h10 : levelPoint S j (x + unit _ i) ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut true false
  have h01 : levelPoint S j (x + unit _ k) ∉ S.Ω (j + 1) := by simpa [dataCorner] using hOut false true
  have h11 : levelPoint S j (x + unit _ i + unit _ k) ∉ S.Ω (j + 1) := by
    simpa [dataCorner] using hOut true true
  have d00 : dist (levelPoint S j x) y ≤ sp S.L S.k j := by simpa [dataCorner] using hNear false false
  have d10 : dist (levelPoint S j (x + unit _ i)) y ≤ sp S.L S.k j := by
    simpa [dataCorner] using hNear true false
  have d01 : dist (levelPoint S j (x + unit _ k)) y ≤ sp S.L S.k j := by
    simpa [dataCorner] using hNear false true
  have d11 : dist (levelPoint S j (x + unit _ i + unit _ k)) y ≤ sp S.L S.k j := by
    simpa [dataCorner] using hNear true true
  have h₁ := h i x h00 h10 hIn d00 d10
  have h₂ := h k (x + unit _ i) h10 h11 hIn d10 d11
  have h₃ := h i (x + unit _ k) h01 (by rwa [add_right_comm]) hIn d01 (by rwa [add_right_comm])
  have h₄ := h k x h00 h01 hIn d00 d01
  have hP := SmallPlaquettes.plaq_congr _ _ i k x h₁ h₂ h₃ h₄
  rw [← hP]
  exact hReg
theorem critical_regular_averaged_data_plaquette (S : SeqDom) (U : Cfg[S])
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (j : ℕ) (i k : Fin 4) (x : Level[S, j]) {ε : ℝ}
    (hReg : RegularData S (layerData S U) ε) (hp : IsDataPlaquette S j i k x) :
    hs ((plaq (averaged S U j) i k x : Mat) - 1) ≤ ε := by
  exact critical_regular_averaged_data_plaquette_of_bound S U hRM j i k x hp (hReg j i k x hp)


private theorem criticalRegular_edgeBox_subset {n : ℕ} [NeZero n] {h : ℕ}
    (z : Site n) {i k : Fin 4} (hik : i ≠ k) (shift : Bool) :
    boxR (ofs z (if shift then Pi.single k ((2 * h + 1 : ℕ) : ℤ) else 0))
      (loD h) (hiD h i i) ⊆ boxR z (loD h) (hiD h i k) := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨(if shift then Pi.single k ((2 * h + 1 : ℕ) : ℤ) else 0) + v, ?_, ofs_ofs _ _ _⟩
  intro ν
  have h := hv ν
  by_cases hi : ν = i
  · subst ν
    cases shift <;> simpa [loD, hiD, Pi.single_eq_of_ne hik] using h
  by_cases hk : ν = k
  · subst ν
    cases shift <;> simp [loD, hiD, hi] at h ⊢ <;> omega
  cases shift <;> simpa [loD, hiD, hi, hk, Pi.single_eq_of_ne hk] using h

/-- Inside a prescribed layer, its local configuration has the data plaquette bound. -/
theorem critical_regular_layer_data_plaquette_on (S : SeqDom) (V : LBond S → Matˣ) (j : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) {Z : Set Torus[S]} (hData : RegularDataOn S Z V ε)
    {P : Set (Level[S, j])} (hj : j ≤ S.k) (hP : ∀ x ∈ P, levelPoint S j x ∈ S.Γ j ∩ Z)
    (i k : Fin 4) (x : Level[S, j]) (hx : PlaqIn P i k x) :
    hs ((plaq (layerConfig S V j) i k x : Mat) - 1) ≤ ε := by
  classical
  by_cases hDir : i = k
  · subst k
    rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    exact hε
  have hCorner (a b : Bool) : levelPoint S j (dataCorner S j i k x a b) ∈ S.Γ j := by
    apply fun h => (hP _ h).1
    cases a <;> cases b <;> simp [dataCorner]
    · exact hx.1
    · exact hx.2.2.1
    · exact hx.2.1
    · exact hx.2.2.2
  have hSpec : IsDataPlaquette S j i k x :=
    ⟨hj, hDir, ⟨false, false, (hCorner false false).1.1⟩, fun a b => (hCorner a b).2⟩
  have hEdge (ν : Fin 4) (z : Level[S, j]) (hz : z ∈ P) (hz' : z + unit _ ν ∈ P) :
      dataAtLevel S V j ν z = layerConfig S V j ν z := by
    have hRow : SequenceIndex.IsLayerBond S (j, levelPoint S j z, ν) := by
      unfold SequenceIndex.IsLayerBond
      rw [← levelPoint_step S hj]
      exact ⟨hj, (hP z hz).1.1.2, Or.inl (hP z hz).1.1.1, (hP z hz).1.2, (hP _ hz').1.2⟩
    cases j with
    | zero => rfl
    | succ j => simp only [dataAtLevel, layerConfig, dite_eq_left hRow]
  have hCross : x + unit _ k + unit _ i ∈ P := by
    rw [add_right_comm]
    exact hx.2.2.2
  have hEq := SmallPlaquettes.plaq_congr _ _ i k x
    (hEdge i x hx.1 hx.2.1) (hEdge k _ hx.2.1 hx.2.2.2)
    (hEdge i _ hx.2.2.1 hCross) (hEdge k x hx.1 hx.2.2.1)
  rw [← hEq]
  refine hData j i k x hSpec fun a b => (hP _ ?_).2
  cases a <;> cases b <;> simp only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero]
  · exact hx.1
  · exact hx.2.2.1
  · exact hx.2.1
  · exact hx.2.2.2
theorem critical_regular_layer_data_plaquette (S : SeqDom) (V : LBond S → Matˣ) (j : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hData : RegularData S V ε)
    {P : Set (Level[S, j])} (hj : j ≤ S.k) (hP : ∀ x ∈ P, levelPoint S j x ∈ S.Γ j)
    (i k : Fin 4) (x : Level[S, j]) (hx : PlaqIn P i k x) :
    hs ((plaq (layerConfig S V j) i k x : Mat) - 1) ≤ ε := by
  exact critical_regular_layer_data_plaquette_on S V j hε (fun l i k x hp _ => hData l i k x hp)
    hj (fun x hx => ⟨hP x hx, Set.mem_univ _⟩) i k x hx


/-- On a region of one layer, the actual averaged field reads the
prescribed data on every bond and plaquette of the region. -/
theorem critical_regular_layer_plaquettes_on (S : SeqDom) (U : Cfg[S]) (j : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) {Z : Set Torus[S]} (hData : RegularDataOn S Z (layerData S U) ε)
    {P : Set (Level[S, j])} (hj : j ≤ S.k) (hP : ∀ x ∈ P, levelPoint S j x ∈ S.Γ j ∩ Z) :
    BlockHolonomies.PlaqBoundHS (averaged S U j) P ε := by
  have hEdge (i : Fin 4) (x : Level[S, j]) (hx : x ∈ P) (hx' : x + unit _ i ∈ P) :
      layerConfig S (layerData S U) j i x = averaged S U j i x := by
    have hs := (hP x hx).1
    have ht := (hP _ hx').1
    apply criticalRegular_layer_read S U i x
    unfold SequenceIndex.IsLayerBond
    rw [← levelPoint_step S hj]
    exact ⟨hj, hs.1.2, Or.inl hs.1.1, hs.2, ht.2⟩
  intro i k x hx
  have hCross : x + unit _ k + unit _ i ∈ P := by
    rw [add_right_comm]
    exact hx.2.2.2
  have hEq := SmallPlaquettes.plaq_congr _ _ i k x
    (hEdge i x hx.1 hx.2.1) (hEdge k _ hx.2.1 hx.2.2.2)
    (hEdge i _ hx.2.2.1 hCross) (hEdge k x hx.1 hx.2.2.1)
  rw [← hEq]
  exact critical_regular_layer_data_plaquette_on S (layerData S U) j hε hData hj hP i k x hx
theorem critical_regular_layer_plaquettes (S : SeqDom) (U : Cfg[S]) (j : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (hData : RegularData S (layerData S U) ε)
    {P : Set (Level[S, j])} (hj : j ≤ S.k) (hP : ∀ x ∈ P, levelPoint S j x ∈ S.Γ j) :
    BlockHolonomies.PlaqBoundHS (averaged S U j) P ε := by
  exact critical_regular_layer_plaquettes_on S U j hε (fun l i k x hp _ => hData l i k x hp)
    hj (fun x hx => ⟨hP x hx, Set.mem_univ _⟩)


/-- An exterior top-scale plaquette is bounded by the one-step
regular-averaging estimate applied to the prescribed lower data. -/
theorem critical_regular_exterior_top_plaquette_on [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (S : SeqDom), S.L = L → ∀ j < S.k, ∀ (U : Cfg[S]),
    (∀ c, layerData S U c ∈ G.carrier) →
    ∀ (ε : ℝ), 0 ≤ ε → ε * (L : ℝ)^2 ≤ c₀ → (2 ^ 27 * (N : ℝ)) * (L : ℝ)^2 * ε ≤ 1 →
      ∀ (Z : Set Torus[S]), RegularDataOn S Z (layerData S U) ε →
    ∀ i k (x : Level[S, j + 1]), i ≠ k →
      let z := up (hS S) S.mT S.k j x
      (∀ y ∈ boxR z (loD (hS S)) (hiD (hS S) i k), levelPoint S j y ∈ S.Γ j ∩ Z) →
      hs ((plaq (averaged S U (j + 1)) i k x : Mat) - 1) ≤ 2 * (L : ℝ)^2 * ε := by
  let h := (L - 1) / 2
  obtain ⟨cA, hcA, hA⟩ := regular_averages_i_G G hGc (NeZero.pos N)
  choose c hc hAvg using fun i : Fin 4 => avgM_eq_avgB G hGc h i
  let cM := Finset.univ.inf' Finset.univ_nonempty c
  have hcM : 0 < cM := (Finset.lt_inf'_iff _).2 fun i _ => hc i
  let c₀ := min cA cM
  refine ⟨c₀, lt_min hcA hcM, ?_⟩
  intro S hSL j hj U hDataG ε hε hSmall hQuad Z hReg i k x hik z hBox
  have hh : hS S = h := by rw [hS, hSL]
  have hhL : 2 * h + 1 = L := by rw [← hh, ← L_eq S, hSL]
  have hL : (1 : ℝ) ≤ L := by rw [← hSL]; exact_mod_cast S.Lpos
  have hεM : ε ≤ cM :=
    (le_mul_of_one_le_right hε (one_le_pow₀ hL)).trans (hSmall.trans (min_le_right _ _))
  have hSize : 4 * h + 4 ≤ nn (hS S) S.mT S.k j := by
    rw [← hh]
    exact RetainedInteriorAveragesStep.level_size S hj
  let V := layerConfig S (layerData S U) j
  have hVG : IsGField G V := by
    intro ν y
    classical
    unfold V layerConfig
    dsimp only
    split
    · exact hDataG _
    · exact G.carrier.one_mem
  have hz : z = up (hS S) S.mT S.k j x := rfl
  have hBox' : ∀ y ∈ boxR z (loD h) (hiD h i k), levelPoint S j y ∈ S.Γ j ∩ Z := by
    simpa only [hh] using hBox
  have hP (ν μ : Fin 4) (y : Level[S, j]) (hy : PlaqIn (boxR z (loD h) (hiD h i k)) ν μ y) :
      hs ((plaq V ν μ y : Mat) - 1) ≤ ε :=
    critical_regular_layer_data_plaquette_on S (layerData S U) j hε hReg hj.le hBox' ν μ y hy
  have hEdge {d e : Fin 4} (hne : d ≠ e) (shift : Bool)
      (hMain : hiD h d e = hiD h i k) :
      let p := ofs z (if shift then Pi.single e ((2 * h + 1 : ℕ) : ℤ) else 0)
      avgM (averaged S U j) p d h = avgB G V p d (2 * h + 1) (offP h) (ordG h) := by
    intro p
    have hSub := criticalRegular_edgeBox_subset (h := h) z hne shift
    rw [hMain] at hSub
    have hStep : avgM (averaged S U j) p d h = avgM V p d h := by
      refine avgM_local (by omega : 4 * h + 2 ≤ nn (hS S) S.mT S.k j) ?_
      intro ν y hy hy'
      have hMem (z' : Level[S, j]) (hz' : Bm p h z' ∨ Bp p h d z') :
          z' ∈ boxR p (loD h) (hiD h d d) := by
        refine ⟨rep p h z', fun a => ?_, (StraightExtension.ofs_rep p h z').symm⟩
        have hr := StraightExtension.rep_bounds hz' a
        by_cases ha : a = d
        · simpa [loD, hiD, ha] using hr
        · have hShort : -(h : ℤ) ≤ rep p h z' a ∧ rep p h z' a ≤ h :=
            hz'.elim (fun h => h a) (fun h => (h a).1 ha)
          simpa [loD, hiD, ha] using hShort
      have hy₀ := (hBox' y (hSub (hMem y hy))).1
      have hy₁ := (hBox' _ (hSub (hMem _ hy'))).1
      symm
      apply criticalRegular_layer_read S U
      unfold SequenceIndex.IsLayerBond
      rw [← levelPoint_step S hj.le]
      exact ⟨hj.le, hy₀.1.2, Or.inl hy₀.1.1, hy₀.2, hy₁.2⟩
    refine hStep.trans (hAvg d V hVG hSize p ε hε (hεM.trans (Finset.inf'_le _ (Finset.mem_univ d))) ?_)
    intro ν μ y hy
    exact hP ν μ y ⟨hSub hy.1, hSub hy.2.1, hSub hy.2.2.1, hSub hy.2.2.2⟩
  have hFlip : hiD h k i = hiD h i k := by
    funext σ
    by_cases hI : σ = i <;> by_cases hK : σ = k <;> simp [hiD, hI, hK]
  have h₁ := hEdge hik false rfl
  have h₂ := hEdge hik.symm true hFlip
  have h₃ := hEdge hik true rfl
  have h₄ := hEdge hik.symm false hFlip
  simp only [Bool.false_eq_true, ite_false, ite_true, ofs_zero] at h₁ h₂ h₃ h₄
  have hxI : up (hS S) S.mT S.k j (x + unit _ i) =
      ofs z (Pi.single i ((2 * h + 1 : ℕ) : ℤ)) := by
    simpa only [z, hh] using (SFCov.ofs_up_single (hS S) S.mT S.k j hj x i).symm
  have hxK : up (hS S) S.mT S.k j (x + unit _ k) =
      ofs z (Pi.single k ((2 * h + 1 : ℕ) : ℤ)) := by
    simpa only [z, hh] using (SFCov.ofs_up_single (hS S) S.mT S.k j hj x k).symm
  have hParam (p : Level[S, j]) (d : Fin 4) :
      avgM (averaged S U j) p d (hS S) = avgM (averaged S U j) p d h :=
    congrArg (avgM (averaged S U j) p d) hh
  have heq : plaq (averaged S U (j + 1)) i k x = plaqAvg G V z i k (2 * h + 1) (offP h) (ordG h) := by
    rw [plaq_eq]
    change Mcfg (hS S) S.mT S.k (fun _ => True) logUnit j (averaged S U j) i x *
        Mcfg (hS S) S.mT S.k (fun _ => True) logUnit j (averaged S U j) k (x + unit _ i) *
        (Mcfg (hS S) S.mT S.k (fun _ => True) logUnit j (averaged S U j) i (x + unit _ k))⁻¹ *
        (Mcfg (hS S) S.mT S.k (fun _ => True) logUnit j (averaged S U j) k x)⁻¹ = _
    rw [Mcfg_LogM, Mcfg_LogM, Mcfg_LogM, Mcfg_LogM, hxI, hxK, ← hz,
      hParam z i, hParam _ k, hParam _ i, hParam z k, h₁, h₂, h₃, h₄]
    rfl
  rw [heq]
  have hSm : ε * ((2 * h + 1 : ℕ) : ℝ)^2 ≤ cA := by
    rw [hhL]
    exact hSmall.trans (min_le_left _ _)
  obtain ⟨ha, hb⟩ := hA V hVG h hSize z i k hik ε hε hSm hP
  have h := ha.trans (add_le_add hb le_rfl)
  conv at h => rhs; rw [hhL]
  exact h.trans ((CriticalRegularArith.average_plaquettes (L := (L : ℝ))
    (C₀ := 2 ^ 27 * (N : ℝ)) hε hQuad).trans_eq (by ring))
theorem critical_regular_exterior_top_plaquette [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (S : SeqDom), S.L = L → ∀ j < S.k, ∀ (U : Cfg[S]),
    (∀ c, layerData S U c ∈ G.carrier) →
    ∀ (ε : ℝ), 0 ≤ ε → ε * (L : ℝ)^2 ≤ c₀ → (2 ^ 27 * (N : ℝ)) * (L : ℝ)^2 * ε ≤ 1 →
      RegularData S (layerData S U) ε →
    ∀ i k (x : Level[S, j + 1]), i ≠ k →
      let z := up (hS S) S.mT S.k j x
      (∀ y ∈ boxR z (loD (hS S)) (hiD (hS S) i k), levelPoint S j y ∈ S.Γ j) →
      hs ((plaq (averaged S U (j + 1)) i k x : Mat) - 1) ≤ 2 * (L : ℝ)^2 * ε := by
  obtain ⟨c₀, hc₀, h⟩ := critical_regular_exterior_top_plaquette_on G hGc L
  refine ⟨c₀, hc₀, ?_⟩
  intro S hSL j hj U hGroup ε hε hSmall hQuad hData i k x hik z hBox
  exact h S hSL j hj U hGroup ε hε hSmall hQuad Set.univ (fun l i k x hp _ => hData l i k x hp)
    i k x hik (fun y hy => ⟨hBox y hy, Set.mem_univ _⟩)


private theorem observation_plaquette_parent (S : SeqDom) {n : ℕ} (hn : n < S.k)
    {i k : Fin 4} (hik : i ≠ k) (x : Level[S, n + 1]) (y : Level[S, n])
    (hy : y ∈ boxR (up (hS S) S.mT S.k n x) (loD (hS S)) (hiD (hS S) i k)) :
    ∃ a b, parent S n y = dataCorner S (n + 1) i k x a b := by
  obtain ⟨v, hv, rfl⟩ := hy
  let h := hS S
  let z := up h S.mT S.k n x
  let ℓ : ℤ := ((2 * h + 1 : ℕ) : ℤ)
  let a : Bool := decide ((h : ℤ) < v i)
  let b : Bool := decide ((h : ℤ) < v k)
  let s : Fin 4 → ℤ := if a then Pi.single i ℓ else 0
  let t : Fin 4 → ℤ := if b then Pi.single k ℓ else 0
  let d := v - s - t
  have hEval (c : Bool) (u μ : Fin 4) :
      (if c then Pi.single u ℓ else (0 : Fin 4 → ℤ)) μ =
        if μ = u then (if c then ℓ else 0) else 0 := by
    cases c <;> by_cases hm : μ = u
    · simp only [Bool.false_eq_true, ite_false, Pi.zero_apply, hm, ite_true]
    · simp only [Bool.false_eq_true, ite_false, Pi.zero_apply, hm]
    · subst μ
      simp only [ite_true, Pi.single_eq_same]
    · simp only [ite_true, hm, ite_false, Pi.single_eq_of_ne hm]
  have hIn : InM h d := by
    intro μ
    have hCoord := hv μ
    change -(h : ℤ) ≤ v μ ∧ v μ ≤ (if μ = i ∨ μ = k then 3 * (h : ℤ) + 1 else h) at hCoord
    change -(h : ℤ) ≤ v μ - s μ - t μ ∧ v μ - s μ - t μ ≤ h
    rw [show s μ = _ from hEval a i μ, show t μ = _ from hEval b k μ]
    by_cases hi : μ = i
    · subst μ
      simp only [true_or, ite_true] at hCoord
      by_cases hvi : (h : ℤ) < v i
      · simp only [hik, a, hvi, decide_true, ite_true, ite_false, sub_zero]
        dsimp [ℓ]
        omega
      · simpa only [hik, a, hvi, decide_false, Bool.false_eq_true, ite_false, ite_true, sub_zero]
          using And.intro hCoord.1 (le_of_not_gt hvi)
    by_cases hk : μ = k
    · subst μ
      simp only [or_true, ite_true] at hCoord
      by_cases hvk : (h : ℤ) < v k
      · simp only [hik.symm, b, hvk, decide_true, ite_true, ite_false, sub_zero]
        dsimp [ℓ]
        omega
      · simpa only [hik.symm, b, hvk, decide_false, Bool.false_eq_true, ite_false, ite_true, sub_zero]
          using And.intro hCoord.1 (le_of_not_gt hvk)
    simpa only [hi, hk, or_self, ite_false, sub_zero] using hCoord
  have hShift (u : Level[S, n + 1]) (μ : Fin 4) (c : Bool) :
      up h S.mT S.k n (u + if c then unit _ μ else 0) =
        ofs (up h S.mT S.k n u) (if c then Pi.single μ ℓ else 0) := by
    cases c
    · simp only [Bool.false_eq_true, ite_false, add_zero, ofs_zero]
    · simp only [ite_true]
      exact (SFCov.ofs_up_single h S.mT S.k n hn u μ).symm
  let w := dataCorner S (n + 1) i k x a b
  have hUp : up h S.mT S.k n w = ofs z (s + t) := by
    dsimp only [w, dataCorner]
    rw [hShift, hShift, ofs_ofs]
  have hChild : ofs (up h S.mT S.k n w) d = ofs z v := by
    rw [hUp, ofs_ofs, show s + t + d = v by dsimp only [d]; abel]
  refine ⟨a, b, ?_⟩
  change parent S n (ofs z v) = w
  rw [← hChild]
  exact parent_of_child S hn w d hIn

/-- All actual top-scale plaquettes in the observation box obey the
same data bound, whether the top plaquette touches the terminal domain
or its lower averaging box is exterior. -/
theorem critical_regular_top_plaquettes_on [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ n < S.k, ∀ (U : Cfg[S]) (V : LBond S → Matˣ) (ε : ℝ),
      (∀ c, V c ∈ G.carrier) → layerData S U = V → 0 ≤ ε →
      ε * (L : ℝ)^2 ≤ c₀ → (2 ^ 27 * (N : ℝ)) * (L : ℝ)^2 * ε ≤ 1 →
      ∀ (Z : Set Torus[S]), RegularDataOn S Z V ε →
    ∀ P : Set (Level[S, n + 1]),
      (∀ x ∈ P, levelPoint S (n + 1) x ∉ S.Ω (n + 2) ∧ levelPoint S (n + 1) x ∈ Z) →
      (∀ i k x, i ≠ k → PlaqIn P i k x →
        ∀ y ∈ boxR (up (hS S) S.mT S.k n x) (loD (hS S)) (hiD (hS S) i k),
          levelPoint S n y ∈ S.Ω n ∩ Z) →
      BlockHolonomies.PlaqBoundHS (averaged S U (n + 1)) P (2 * (L : ℝ)^2 * ε) := by
  obtain ⟨c₀, hc₀, hExterior⟩ := critical_regular_exterior_top_plaquette_on G hGc L
  refine ⟨c₀, hc₀, ?_⟩
  intro S hSL hRM n hn U V ε hGroup hData hε hSmall hQuad Z hReg P hOutside hLower
  subst V
  intro i k x hP
  by_cases hik : i = k
  · subst k
    rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    exact mul_nonneg (by positivity) hε
  have hCorner (a b : Bool) : dataCorner S (n + 1) i k x a b ∈ P := by
    cases a <;> cases b
    · simpa only [dataCorner, Bool.false_eq_true, ite_false, add_zero] using hP.1
    · simpa only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hP.2.2.1
    · simpa only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero] using hP.2.1
    · simpa only [dataCorner, ite_true] using hP.2.2.2
  by_cases hTouch : ∃ a b, levelPoint S (n + 1) (dataCorner S (n + 1) i k x a b) ∈ S.Ω (n + 1)
  · have hSpec : IsDataPlaquette S (n + 1) i k x :=
      ⟨hn.succ_le, hik, hTouch, fun a b => (hOutside _ (hCorner a b)).1⟩
    have hOne : (1 : ℝ) ≤ L := by rw [← hSL]; exact_mod_cast S.Lpos
    exact (critical_regular_averaged_data_plaquette_of_bound S U hRM (n + 1) i k x hSpec
      (hReg (n + 1) i k x hSpec (fun a b => (hOutside _ (hCorner a b)).2))).trans
      (le_mul_of_one_le_left hε (by nlinarith only [hOne]))
  · push Not at hTouch
    have hLayer (y : Level[S, n])
        (hy : y ∈ boxR (up (hS S) S.mT S.k n x) (loD (hS S)) (hiD (hS S) i k)) :
        levelPoint S n y ∈ S.Γ n ∩ Z := by
      obtain ⟨a, b, hp⟩ := observation_plaquette_parent S hn hik x y hy
      let p := parentCoordinate S n y
      have hRepr : ofs (up (hS S) S.mT S.k n (parent S n y)) (offP (hS S) p) = y := by
        exact (parentCoordinate_eq_ofs S hn y).symm
      have hOut := exterior_child S hn (parent S n y) (by rw [hp]; exact hTouch a b) p
      rw [hRepr] at hOut
      exact ⟨⟨⟨(hLower i k x hik hP y hy).1, levelPoint_mem_lattice S hn.le y⟩, hOut⟩,
        (hLower i k x hik hP y hy).2⟩
    exact hExterior S hSL n hn U hGroup ε hε hSmall hQuad Z hReg i k x hik
      hLayer
theorem critical_regular_top_plaquettes [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (L : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ n < S.k, ∀ (U : Cfg[S]) (V : LBond S → Matˣ) (ε : ℝ),
      (∀ c, V c ∈ G.carrier) → layerData S U = V → 0 ≤ ε →
      ε * (L : ℝ)^2 ≤ c₀ → (2 ^ 27 * (N : ℝ)) * (L : ℝ)^2 * ε ≤ 1 →
      RegularData S V ε →
    ∀ P : Set (Level[S, n + 1]),
      (∀ x ∈ P, levelPoint S (n + 1) x ∉ S.Ω (n + 2)) →
      (∀ i k x, i ≠ k → PlaqIn P i k x →
        ∀ y ∈ boxR (up (hS S) S.mT S.k n x) (loD (hS S)) (hiD (hS S) i k),
          levelPoint S n y ∈ S.Ω n) →
      BlockHolonomies.PlaqBoundHS (averaged S U (n + 1)) P (2 * (L : ℝ)^2 * ε) := by
  obtain ⟨c₀, hc₀, h⟩ := critical_regular_top_plaquettes_on G hGc L
  refine ⟨c₀, hc₀, ?_⟩
  intro S hSL hRM n hn U V ε hGroup hData hε hSmall hQuad hReg P hOutside hLower
  exact h S hSL hRM n hn U V ε hGroup hData hε hSmall hQuad Set.univ
    ((regularDataOn_univ_iff S V ε).2 hReg) P
    (fun x hx => ⟨hOutside x hx, Set.mem_univ _⟩)
    (fun i k x hik hx y hy => ⟨hLower i k x hik hx y hy, Set.mem_univ _⟩)


private theorem observation_lower_box_distance (S : SeqDom) {n : ℕ} (hn : n < S.k)
    (i k : Fin 4) (x : Level[S, n + 1]) (y : Level[S, n])
    (hy : y ∈ boxR (up (hS S) S.mT S.k n x) (loD (hS S)) (hiD (hS S) i k)) :
    dist (levelPoint S n y) (levelPoint S (n + 1) x) ≤ 2 * sp S.L S.k (n + 1) := by
  obtain ⟨v, hv, rfl⟩ := hy
  rw [levelPoint_ofs S hn.le, levelPoint_up S hn x, dist_eq_norm, add_sub_cancel_left]
  have ha := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have han := Lattices.sp_pos (k := S.k) S.Lpos n
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le)).2 fun a => ?_
  have hCoord := hv a
  change -(hS S : ℤ) ≤ v a ∧
    v a ≤ (if a = i ∨ a = k then 3 * (hS S : ℤ) + 1 else hS S) at hCoord
  have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by
    exact_mod_cast L_eq S
  have hVnat : |v a| ≤ (2 * (2 * hS S + 1) : ℕ) := by
    apply abs_le.mpr
    push_cast
    split at hCoord <;> omega
  have hV : |(v a : ℝ)| ≤ 2 * S.L := by rw [hL]; exact_mod_cast hVnat
  refine (Lattices.norm_coe_le _).trans ?_
  rw [abs_mul, abs_of_pos han, SeqDom.sp_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hV han.le

/-- Top data and lower-block regularity on the single observation ball.
The bounds apply to the canonical averages of the original field. -/
theorem critical_regular_observation_data_on_ball_on [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c₀ cReg : ℝ, 0 < c₀ ∧ 0 < cReg ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ n < S.k, ∀ (U : Cfg[S]) (V : LBond S → Matˣ) (α ε : ℝ),
      (∀ c, V c ∈ G.carrier) → layerData S U = V →
      0 ≤ α → 0 ≤ ε → (L : ℝ)^2 * α ≤ cReg → ε * (L : ℝ)^2 ≤ c₀ →
      (2 ^ 27 * (N : ℝ)) * (L : ℝ)^2 * ε ≤ 1 → IsGField G U →
      ∀ (Z : Set Torus[S]), RetainedBaseFieldBounds hG (S.ef ⁻¹' Z) U α → RegularDataOn S Z V ε →
    ∀ (z : Torus[S]) (D : ℝ), 0 ≤ D →
      closedBall z ((D + 2) * sp S.L S.k (n + 1)) ⊆ S.Ω n \ S.Ω (n + 2) →
      closedBall z ((D + 2) * sp S.L S.k (n + 1)) ⊆ Z →
      let P := {x : Level[S, n + 1] | levelPoint S (n + 1) x ∈ closedBall z (D * sp S.L S.k (n + 1))}
      (∀ j ≤ n, ∀ i x, levelPoint S (j + 1) x ∈ closedBall z (D * sp S.L S.k (n + 1)) →
        averaged S U (j + 1) i x ∈ G.carrier) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U (n + 1)) P (2 * (L : ℝ)^2 * ε) ∧
      ∀ j ≤ n, ∀ y : Level[S, j + 1],
        levelPoint S (j + 1) y ∈ closedBall z (D * sp S.L S.k (n + 1)) →
        let b := up (hS S) S.mT S.k j y
        (∀ i x, Bm b (hS S) x → Bm b (hS S) (x + unit _ i) → averaged S U j i x ∈ G.carrier) ∧
        BlockHolonomies.PlaqBoundHS (averaged S U j) (BlockHolonomies.RegB b (hS S)) (2 * α) := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  obtain ⟨cReg, hcReg, hRegional⟩ := retained_regional_regular_averages G hGc h hh
  obtain ⟨c₀, hc₀, hTop⟩ := critical_regular_top_plaquettes_on G hGc L
  refine ⟨c₀, cReg, hc₀, hcReg, ?_⟩
  intro S hSL hRM n hn U V α ε hGroup hData hα hε hSmall hCut hQuad hU Z hReg hV z D hD hBall hBallZ P
  have hhS : hS S = h := by rw [hS, hSL]
  have hInput : (S.L : ℝ)^2 * α ≤ cReg := by simpa only [hSL] using hSmall
  have ha := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hNear (y q : Torus[S]) (hy : y ∈ closedBall z (D * sp S.L S.k (n + 1)))
      (hq : dist q y ≤ 2 * sp S.L S.k (n + 1)) :
      q ∈ (S.Ω n \ S.Ω (n + 2)) ∩ Z := by
    have h := Metric.mem_closedBall.mpr
      ((dist_triangle q y z).trans ((add_le_add hq (Metric.mem_closedBall.mp hy)).trans_eq
        (show 2 * sp S.L S.k (n + 1) + D * sp S.L S.k (n + 1) =
          (D + 2) * sp S.L S.k (n + 1) by ring)))
    exact ⟨hBall h, hBallZ h⟩
  have hLocal (j : ℕ) (hj : j ≤ n) (i : Fin 4) (y : Level[S, j + 1])
      (hy : levelPoint S (j + 1) y ∈ closedBall z (D * sp S.L S.k (n + 1))) :=
    retained_parent_region_regular_at_scale_of_local_plaquettes S hG U (hhS.symm ▸ hRegional) hU hα hInput
      (hj.trans_lt hn) y i hj ((S.ef ⁻¹' Z) ∩ S.toDomSeq.Ω n)
      (fun x hx => by
        have h := hNear _ _ hy ((parentRegionSite_distance S (hj.trans_lt hn) i y x hx).trans
          ((mul_le_mul_of_nonneg_left (S.sp_mono (Nat.succ_le_succ hj)) (by norm_num)).trans
            (by linarith only [ha])))
        exact ⟨h.2, S.mem_toDomSeq_Ω.mpr h.1.1⟩)
      (fun i k x _ hx => (hReg n hn.le).1 i k x hx)
  refine ⟨fun j hj i x hx => (hLocal j hj i x hx).1, ?_, ?_⟩
  · apply hTop S hSL hRM n hn U V ε hGroup hData hε hCut hQuad Z hV P
    · intro x hx
      have h := hNear _ _ hx (by rw [dist_self]; positivity)
      exact ⟨h.1.2, h.2⟩
    · intro i k x hik hx y hy
      have h := hNear _ _ hx.1 (observation_lower_box_distance S hn i k x y hy)
      exact ⟨h.1.1, h.2⟩
  · intro j hj y hy b
    have hLocal' := (hLocal j hj 0 y hy).2
    have hSub : BlockHolonomies.RegB b (hS S) ⊆ twoBlocks b (hS S) 0 :=
      RetainedAxialSmallness.left_subset b (hS S) 0
    have hBm (x : Level[S, j]) (hx : Bm b (hS S) x) : x ∈ twoBlocks b (hS S) 0 :=
      hSub ⟨rep b (hS S) x, hx, (StraightExtension.ofs_rep b (hS S) x).symm⟩
    refine ⟨fun i x hx hx' => hLocal'.1 ⟨x, i, true⟩ (hBm x hx) (hBm _ hx'), ?_⟩
    intro i k x hx
    have hX := hLocal'.2 i k x ⟨hSub hx.1, hSub hx.2.1, hSub hx.2.2.1, hSub hx.2.2.2⟩
    have hK : ((S.L : ℝ)^2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.Lpos))
    exact hX.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hK) (by positivity)).trans_eq
      (mul_one _))
theorem critical_regular_observation_data_on_ball [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c₀ cReg : ℝ, 0 < c₀ ∧ 0 < cReg ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ n < S.k, ∀ (U : Cfg[S]) (V : LBond S → Matˣ) (α ε : ℝ),
      (∀ c, V c ∈ G.carrier) → layerData S U = V →
      0 ≤ α → 0 ≤ ε → (L : ℝ)^2 * α ≤ cReg → ε * (L : ℝ)^2 ≤ c₀ →
      (2 ^ 27 * (N : ℝ)) * (L : ℝ)^2 * ε ≤ 1 → RegularField S hG U α → RegularData S V ε →
    ∀ (z : Torus[S]) (D : ℝ), 0 ≤ D →
      closedBall z ((D + 2) * sp S.L S.k (n + 1)) ⊆ S.Ω n \ S.Ω (n + 2) →
      let P := {x : Level[S, n + 1] | levelPoint S (n + 1) x ∈ closedBall z (D * sp S.L S.k (n + 1))}
      (∀ j ≤ n, ∀ i x, levelPoint S (j + 1) x ∈ closedBall z (D * sp S.L S.k (n + 1)) →
        averaged S U (j + 1) i x ∈ G.carrier) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U (n + 1)) P (2 * (L : ℝ)^2 * ε) ∧
      ∀ j ≤ n, ∀ y : Level[S, j + 1],
        levelPoint S (j + 1) y ∈ closedBall z (D * sp S.L S.k (n + 1)) →
        let b := up (hS S) S.mT S.k j y
        (∀ i x, Bm b (hS S) x → Bm b (hS S) (x + unit _ i) → averaged S U j i x ∈ G.carrier) ∧
        BlockHolonomies.PlaqBoundHS (averaged S U j) (BlockHolonomies.RegB b (hS S)) (2 * α) := by
  obtain ⟨c₀, cReg, hc₀, hcReg, h⟩ := critical_regular_observation_data_on_ball_on G hGc hG L hL
  refine ⟨c₀, cReg, hc₀, hcReg, ?_⟩
  intro S hSL hRM n hn U V α ε hGroup hData hα hε hSmall hCut hQuad hReg hV z D hD hBall
  have hReg' := retained_base_bounds_of_regular hG S U hα hReg
  exact h S hSL hRM n hn U V α ε hGroup hData hα hε hSmall hCut hQuad hReg.1 Set.univ
    (by simpa only [Set.preimage_univ] using hReg') ((regularDataOn_univ_iff S V ε).2 hV)
    z D hD hBall (Set.subset_univ _)


end

end CoreLean.RetainedVariational
