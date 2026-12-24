module

public import CoreLean.RetainedVariationalAveraging
public import CoreLean.UnitLatticeIVIsoPairs
public import CoreLean.RetainedStepMinimiser
public import CoreLean.RetainedRegularTerms
public import CoreLean.AxialMinCont
public import CoreLean.ZoneCritical
public import CoreLean.ZoneRegular

@[expose] public section

/-! # The isometries of the torus on the averages and on the axial gauge

For a sequence with `Ω_1 = ⋯ = Ω_J = 𝕋` and `Ω_i = ∅` for `i > J` and a gauge field `U` whose plaquettes are small in the
units of the scale `J`, an isometry `r = (P, t)`, `t ∈ T^{(J)}`:
* `bondIso_of_plaquettes`: the conditions of the transport hold at every block of every scale below `J`;
* `averaged_iso`: `Mʲ(rU) = r_jMʲ(U)` for `j ≤ J` (`Mpow_config`);
* `transport_iso`: the transport from the parent is `𝖳(rU)(r_jx) = 𝖳(U)(x)` (`trans_config`);
* `axial_iso`: `rU` is in the axial gauge if `U` is;
* `seqIso_of_isoGood`, `regularField_iso`: the conditions of `criticalField_config`, and the regularity of `rU`;
* `axial_minimiser_iso`: `U(rV) = rU(V)` for the minimal configurations in the axial gauge.
They enter the proof of property (iv) of the terms of `thm:small-field-step`. -/

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages SFBounds RetainedGauge RelativeAverage BoxGeometry RetainedVariational
  AxialStraightLattice AxialReference LatticePaths LatticeKappa RegularAverages LevelsBridge RetainedUnit BlockPaths RetainedInteriorParentChain
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- **The conditions of the transport of the averages under an isometry** at every block of the scales below `J`, for a
gauge field with `|∂U - 1| ≤ α(a₀/a_J)²` on the torus and `L²α ≤ δ`. -/
theorem bondIso_of_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h → 2 ≤ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ {J : ℕ}, J ≤ S.k → ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ (2 : ℕ) * α ≤ δ → IsGField G U →
      (∀ μ ν x, μ ≠ ν → hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k J) ^ (2 : ℕ)) →
      ∀ (P : SignedPerm) (l : ℕ), l < J → ∀ (tl : Site (nn (hS S) S.mT S.k l)) (y : Site (nn (hS S) S.mT S.k (l + 1)))
        (κ : Fin 4),
        P.BondIso tl (averaged S U l) (up (hS S) S.mT S.k l y) κ (hS S) ∧
          LoopsWithin (P.config tl (averaged S U l)) (P.cImg tl (up (hS S) S.mT S.k l y) κ (hS S)) (P.σ κ) (hS S)
            (1 / 4) := by
  classical
  obtain ⟨δ₁, hδ₁, hChart⟩ := retained_layerConstraintChart_of_positive_row_plaquettes G hGc h hh
  obtain ⟨ci, hci, hIso⟩ := SFAnalytic.averagingBoxesIso_of_perturbed_levels (N := N) h
  refine ⟨min δ₁ (ci / 2), lt_min hδ₁ (by positivity), ?_⟩
  intro S₀ hEq hmM hRM J hJ U α hα hSmall hU hP P l hl tl y κ
  subst h
  have hlk : l + 1 ≤ S₀.k := (Nat.succ_le_of_lt hl).trans hJ
  -- the sequence with the last scale `l + 1`
  let S : SeqDom := fullSeq S₀ (l + 1) hlk
  have hΩ : ∀ i ≤ l + 1, S.Ω i = Set.univ := fun i hi => ite_eq_left hi
  have hΩ' : ∀ i, l + 1 < i → S.Ω i = ∅ := fun i hi => ite_eq_right (by omega)
  have hyT : levelPoint S₀ (l + 1) y ∈ S₀.TL (l + 1) := levelPoint_mem_lattice S₀ hlk y
  let c : LBond S := ⟨(l + 1, levelPoint S₀ (l + 1) y, κ), hlk, hyT, Or.inl (by rw [hΩ _ le_rfl]; exact Set.mem_univ _),
    by show _ ∉ S.Ω (l + 1 + 1); rw [hΩ' _ (by omega)]; exact Set.notMem_empty _,
    by show _ ∉ S.Ω (l + 1 + 1); rw [hΩ' _ (by omega)]; exact Set.notMem_empty _⟩
  let t := δ₁ / (S.L : ℝ)
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have ht : 0 < t := div_pos hδ₁ hL
  have ht' : (S.L : ℝ) * t ≤ δ₁ := by dsimp only [t]; rw [mul_div_cancel₀ _ hL.ne']
  have hSize (i : ℕ) (hi : i < S.k) := RetainedInteriorAveragesStep.level_size S hi
  have ha0 : 0 < a0 S₀ := a0_pos S₀
  have hPl : ∀ μ ν x, μ ≠ ν → hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (c.scale - 1)) ^ (2 : ℕ) := by
    intro μ ν x hμν
    refine (hP μ ν x hμν).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ha0.le
      (Lattices.sp_pos S₀.Lpos J).le) (div_le_div_of_nonneg_left ha0.le (Lattices.sp_pos S₀.Lpos _) ?_) 2) hα)
    exact sp_mono S₀ (show l + 1 - 1 ≤ J by omega)
  obtain ⟨b, hBase, hLevels⟩ := hChart S rfl hSize hRM U α t hα (hSmall.trans (min_le_left _ _)) hU ht.le ht' 0
    (by simpa using ht) c (fun _ μ ν x hμν _ => hPl μ ν x hμν)
  let base := baseOf (hS S) S.mT S.k b (l + 1)
  let V := VBchain (hS S) S.mT S.k G U
  have hn : ∀ i, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k i := hn_of_mM S hmM
  -- the point `0` and its neighbour lie in the region
  have h0 : RB (hS S) (l + 1) κ (l + 1) 0 κ := by
    refine ⟨fun i => dvd_zero _, ?_, ?_⟩
    · intro i
      change -Hw (hS S) (l + 1) (l + 1) ≤ 0 ∧
        (0 : ℤ) ≤ (if i = κ ∨ i = κ then Lz (hS S) ^ (l + 1) else 0) + Hw (hS S) (l + 1) (l + 1)
      rw [Hw_self, neg_zero, add_zero]
      refine ⟨le_rfl, ?_⟩
      split_ifs
      · exact pow_nonneg (Lz_pos (hS S)).le _
      · exact le_rfl
    · intro i
      simp only [Hw_self, neg_zero, zero_add, add_zero, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = κ <;> simp [Pi.single_apply, hi, pow_nonneg (Lz_pos (hS S)).le]
  have hη0 : 0 ≤ 2 * ((S.L : ℝ) ^ (2 : ℕ) * α) := by positivity
  have hη : 2 * ((S.L : ℝ) ^ (2 : ℕ) * α) ≤ ci := by
    have h := hSmall.trans (min_le_right δ₁ (ci / 2))
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
  obtain ⟨tt, htt⟩ : ∃ tt : ∀ i, Site (nn (hS S) S.mT S.k i), tt l = tl :=
    ⟨fun i => if hi : l = i then hi ▸ tl else 0, dite_eq_left rfl⟩
  have hB := hIso P hn tt base (l + 1) κ V (averaged S U) (fun _ => 0)
    (fun _ => 2 * ((S.L : ℝ) ^ (2 : ℕ) * α)) (fun _ => 0)
    (fun i => IsGField.gauge (VBchain_mem _ _ _ G hGc U hU i)) (fun _ _ => ⟨hη0, le_rfl, hη, hci.le⟩)
    (fun i hi ν x hx hx0 hx1 => by
      show _ = AverageHolo.moveC (V i) 0 ν _
      rw [AverageHolo.moveC_zero]
      exact (hLevels.1 i hi.le ν x ⟨hx, hx0, hx1⟩).1)
    (fun i hi ρ x hx hx0 hx1 => by
      refine ⟨fun ν κ' z hz => (hLevels.2.1 i hi ρ x ⟨hx, hx0, hx1⟩ ν κ' z hz).trans ?_, fun ν z _ => ?_⟩
      · have hL' : 1 ≤ (((2 * hS S + 1 : ℕ) : ℝ)) := by rw [← L_eq S]; exact_mod_cast S.Lpos
        have hp : (((((2 * hS S + 1 : ℕ) : ℝ)) ^ 2)⁻¹) ^ (l + 1 - i) ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL'))
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hp) (by norm_num)
      · show ‖(0 : Mat)‖ ≤ 0
        rw [norm_zero])
  have hB' : P.BondIso (tt l) (averaged S U l) (img (hS S) (base l) l 0) κ (hS S) ∧
      LoopsWithin (P.config (tt l) (averaged S U l)) (P.cImg (tt l) (img (hS S) (base l) l 0) κ (hS S)) (P.σ κ) (hS S)
        (1 / 4) := hB l (Nat.lt_succ_self l) κ 0 h0.1 h0.2.1 h0.2.2
  have hImg : img (hS S) (base l) l 0 = up (hS S) S.mT S.k l y := by
    have e1 : img (hS S) (base l) l 0 = base l := by funext i; simp [img, qt, ofs]
    have e2 : base (l + 1) = y := by
      show baseOf (hS S) S.mT S.k b (l + 1) (l + 1) = y
      rw [show baseOf (hS S) S.mT S.k b (l + 1) (l + 1) = crd S (l + 1) (levelPoint S₀ (l + 1) y) from hBase]
      exact RetainedInteriorStraddling.levelCoordinates S₀ hlk y
    rw [e1, ← e2]
    exact (base_up (hS S) S.mT S.k b (l + 1) l (Nat.lt_succ_self l) hlk).symm
  rw [hImg, htt] at hB'
  exact hB'

variable {S : SeqDom} {J : ℕ}

/-- The conditions of the transport at all blocks below `J`, for the isometry `(P, t)`. -/
def IsoGood (P : SignedPerm) (S : SeqDom) (J : ℕ) (t : Site (SequenceAverages.N0 S)) (U : Cfg[S]) : Prop :=
  ∀ l < J, ∀ (y : Site (nn (hS S) S.mT S.k (l + 1))) (κ : Fin 4),
    P.BondIso (levelTrans S l t) (averaged S U l) (up (hS S) S.mT S.k l y) κ (hS S) ∧
      LoopsWithin (P.config (levelTrans S l t) (averaged S U l))
        (P.cImg (levelTrans S l t) (up (hS S) S.mT S.k l y) κ (hS S)) (P.σ κ) (hS S) (1 / 4)

/-- **The averages of the transported configuration**: `Mʲ(rU) = r_jMʲ(U)` for `j ≤ J`. -/
theorem averaged_iso (P : SignedPerm) (hJ : J ≤ S.k) {t : Site (SequenceAverages.N0 S)} (ht : S.ef t ∈ S.TL J)
    {U : Cfg[S]} (hg : P.IsoGood S J t U) :
    ∀ j ≤ J, averaged S (P.config t U) j = P.config (levelTrans S j t) (averaged S U j) := by
  have h0 := levelTrans_zero S t
  have hstep : ∀ j ≤ J, averaged S (P.config (levelTrans S 0 t) U) j = P.config (levelTrans S j t) (averaged S U j) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hup := up_levelTrans S (Nat.lt_of_succ_le hj) hJ t ht
      show Mcfg (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) j (averaged S (P.config (levelTrans S 0 t) U) j) =
        P.config (levelTrans S (j + 1) t) (Mcfg (hS S) S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) j (averaged S U j))
      rw [ih, ← hup]
      refine P.Mcfg_config (hS S) S.mT S.k j (by omega) (levelTrans S (j + 1) t) _ ?_
      intro κ' y' _ x Γ Γ'
      -- the bond of the image is the image of a bond
      obtain ⟨⟨κ, y⟩, hb⟩ := (P.bondEquiv (levelTrans S (j + 1) t)).surjective (κ', y')
      have hb1 : P.σ κ = κ' := by
        have h1 : (P.bondImg (levelTrans S (j + 1) t) (κ, y)).1 = κ' := congrArg Prod.fst hb
        rw [← h1]; unfold bondImg; split_ifs <;> rfl
      have hb2 : up (hS S) S.mT S.k j y' = P.cImg (levelTrans S j t) (up (hS S) S.mT S.k j y) κ (hS S) := by
        have h2 : (P.bondImg (levelTrans S (j + 1) t) (κ, y)).2 = y' := congrArg Prod.snd hb
        rw [← h2, P.up_bondImg (hS S) S.mT S.k j (by omega), hup]
      have h := (hg j (Nat.lt_of_succ_le hj) y κ).2 x Γ Γ'
      rw [hup, hb2, ← hb1]
      exact h.le
  intro j hj
  have := hstep j hj
  rwa [h0] at this

/-- **The transport from the parent of the transported configuration**: `𝖳(rU)(r_jx) = 𝖳(U)(x)`. -/
theorem transport_iso (P : SignedPerm) (hJ : J ≤ S.k) {t : Site (SequenceAverages.N0 S)} (ht : S.ef t ∈ S.TL J)
    {U : Cfg[S]} (hg : P.IsoGood S J t U) {j : ℕ} (hj : j < J) (x : Site (nn (hS S) S.mT S.k j)) :
    transportFromParent S .mean (P.config t U) j (P.apply x + levelTrans S j t) = transportFromParent S .mean U j x := by
  have hjk : j < S.k := hj.trans_le hJ
  obtain ⟨w, hw⟩ : ∃ w, w = parent S j x := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = parentCoordinate S j x := ⟨_, rfl⟩
  have hx : x = ofs (up (hS S) S.mT S.k j w) (offP (hS S) c) := by rw [hw, hc]; exact parentCoordinate_eq_ofs S hjk x
  have hup := up_iso (P := P) S hj hJ t ht w
  have hx' : P.apply x + levelTrans S j t =
      ofs (up (hS S) S.mT S.k j (P.apply w + levelTrans S (j + 1) t)) (offP (hS S) (P.ptsP c)) := by
    rw [hup, hx, P.offP_ptsP, P.apply_ofs, ofs_add_right]
  show trans (averaged S (P.config t U) j) (up (hS S) S.mT S.k j (parent S j (P.apply x + levelTrans S j t))) (hS S)
      (parentCoordinate S j (P.apply x + levelTrans S j t)) =
    trans (averaged S U j) (up (hS S) S.mT S.k j (parent S j x)) (hS S) (parentCoordinate S j x)
  rw [show parent S j (P.apply x + levelTrans S j t) = P.apply w + levelTrans S (j + 1) t by
      rw [hx']; exact parent_of_child S hjk _ _ (offP_inM _ _),
    show parentCoordinate S j (P.apply x + levelTrans S j t) = P.ptsP c by
      rw [hx']; exact parentCoordinate_child S hjk _ _, ← hw, ← hc, P.averaged_iso hJ ht hg j hj.le, hup]
  exact P.trans_config _ _ _ _ _ (hg j hj w 0).1.good0 (hg j hj w 0).1.good0'

omit [NeZero N] in
/-- On a sequence with `Ω_1 = ⋯ = Ω_J = 𝕋`, `Ω_i = ∅` for `i > J`, the axial gauge is the condition at all points of the
scales below `J`. -/
theorem axial_full_iff (hJ : J ≤ S.k) (hΩ : ∀ i ≤ J, S.Ω i = Set.univ) (hΩ' : ∀ i, J < i → S.Ω i = ∅) (U : Cfg[S]) :
    (∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p U) ↔
      ∀ j < J, ∀ x : Site (nn (hS S) S.mT S.k j), transportFromParent S .mean U j x = 1 := by
  have hp : ∀ p : BPt S, p.val.1 = J := fun p => by
    obtain ⟨⟨h1, -⟩, h2⟩ := p.property.2
    rcases lt_trichotomy p.val.1 J with h | h | h
    · exact absurd (by rw [hΩ _ h]; exact Set.mem_univ _) h2
    · exact h
    · rw [hΩ' _ h] at h1; exact absurd h1 (Set.notMem_empty _)
  constructor
  · intro h j hj x
    have hx0 := T_zero_of_mem S (levelPoint_mem_lattice S (hj.le.trans hJ) x)
    obtain ⟨p, hp1, hp2⟩ := (S.blocks_partition_fine hx0).exists
    exact h ⟨p, hp1⟩ j (by rw [hp ⟨p, hp1⟩]; exact hj) x hp2
  · intro h p j hj x _
    exact h j (by rw [← hp p]; exact hj) x

/-- **The axial gauge is preserved by the isometries of the torus.** -/
theorem axial_iso (P : SignedPerm) (hJ : J ≤ S.k) (hΩ : ∀ i ≤ J, S.Ω i = Set.univ) (hΩ' : ∀ i, J < i → S.Ω i = ∅)
    {t : Site (SequenceAverages.N0 S)} (ht : S.ef t ∈ S.TL J) {U : Cfg[S]} (hg : P.IsoGood S J t U)
    (h : ∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p U) :
    ∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p (P.config t U) := by
  rw [axial_full_iff hJ hΩ hΩ'] at h ⊢
  intro j hj x
  obtain ⟨z, rfl⟩ := (P.siteEquiv (levelTrans S j t)).surjective x
  exact (P.transport_iso hJ ht hg hj z).trans (h j hj z)

/-- The data of the isometry for a sequence with `Ω_1 = ⋯ = Ω_J = 𝕋`, `Ω_i = ∅` for `i > J`. -/
theorem isoData_full (P : SignedPerm) (hJ : J ≤ S.k) (hΩ : ∀ i ≤ J, S.Ω i = Set.univ) (hΩ' : ∀ i, J < i → S.Ω i = ∅)
    {t : Site (SequenceAverages.N0 S)} (ht : S.ef t ∈ S.TL J) : P.IsoData S J t where
  le_k := hJ
  mem := ht
  dom i z := by
    by_cases hi : i ≤ J
    · rw [hΩ i hi]; simp
    · rw [hΩ' i (not_le.1 hi)]; simp
  lev q hq := by
    by_contra h
    have h1 := hq.2.2.1
    rw [hΩ' _ (not_le.1 h)] at h1
    simp at h1
  levB q hq := by
    by_contra h
    have h1 : q.2 ∈ S.Ω q.1 := hq.2.1.1
    rw [hΩ' _ (not_le.1 h)] at h1
    simp at h1
  empty i hi := hΩ' i hi

omit [NeZero N] in
/-- The cone conditions of the isometry from the conditions at all blocks. -/
theorem coneIso_of_isoGood (P : SignedPerm) {t : Site (SequenceAverages.N0 S)} {U : Cfg[S]} (hg : P.IsoGood S J t U) :
    ∀ j ≤ J, ∀ κ y, P.ConeIso (hS S) S.mT S.k U (fun j => levelTrans S j t) j κ y := by
  intro j
  induction j with
  | zero => intro _ _ _; trivial
  | succ j ih => exact fun hj κ y => ⟨(hg j hj y κ).1, (hg j hj y κ).2, fun ν z _ => ih (by omega) ν z⟩

/-- The conditions of the transport of the averages of forms (`SeqIso`) from the conditions at all blocks. -/
theorem seqIso_of_isoGood (P : SignedPerm) (hmM : 2 ≤ S.mM) {t : Site (SequenceAverages.N0 S)} (hd : P.IsoData S J t)
    {U : Cfg[S]} (hg : P.IsoGood S J t U) : P.SeqIso S hd U := by
  have hn := hn_of_mM S hmM
  have hP : ∀ j ≤ J, ∀ y, P.ConeIsoP (hS S) S.mT S.k U (fun j => levelTrans S j t) j y := by
    intro j
    induction j with
    | zero => intro _ _; trivial
    | succ j ih =>
      exact fun hj y => ⟨⟨(hg j hj y 0).1.good0, (hg j hj y 0).1.good0'⟩,
        fun ν z _ _ => P.coneIso_of_isoGood hg j (by omega) ν z, fun x => ih (by omega) _⟩
  exact P.seqIso_of_cones S hd U (fun l => (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (hn l))
    (fun c => P.coneIso_of_isoGood hg _ (hd.lev _ c.2) _ _) (fun y => hP _ (hd.levB _ y.2) _)

/-- **The transported configuration is regular with the same constant** (`zone_regularField_config`, for the sequences with
`Ω_1 = ⋯ = Ω_J = 𝕋`). -/
theorem regularField_iso {G : GaugeGroup N} {hG : G.LieInput} (hGc : G.carrier ≤ G.complexified) (P : SignedPerm)
    (hΩ : ∀ i ≤ J, S.Ω i = Set.univ) (hΩ' : ∀ i, J < i → S.Ω i = ∅) (t : Site (SequenceAverages.N0 S)) {U : Cfg[S]}
    {α : ℝ} (hU : RegularField S hG U α) : RegularField S hG (P.config t U) α := by
  obtain ⟨hUG, hUb⟩ := hU
  refine ⟨config_isGField P t hUG, fun i hi => ?_⟩
  by_cases hij : i ≤ J
  · have hΩi := hΩ i hij
    refine ⟨fun μ' ν' x' hne _ => ?_, fun μ x _ _ => ?_⟩
    · obtain ⟨μ, rfl⟩ := P.σ.surjective μ'
      obtain ⟨ν, rfl⟩ := P.σ.surjective ν'
      obtain ⟨x, rfl⟩ : ∃ x, P.apply x + (t - ((if P.neg μ then unit _ (P.σ μ) else 0) +
          (if P.neg ν then unit _ (P.σ ν) else 0))) = x' :=
        ⟨P.inv (x' - (t - ((if P.neg μ then unit _ (P.σ μ) else 0) + (if P.neg ν then unit _ (P.σ ν) else 0)))),
          by rw [SignedPerm.apply_inv', sub_add_cancel]⟩
      rw [hs_plaq_config P t hUG μ ν x]
      refine (hUb i hi).1 μ ν x (fun e => hne (by rw [e])) ?_
      rw [hΩi]
      exact ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, Set.mem_univ _⟩
    · refine P.norm_current_config_le hG hGc (PairConcrete.aC_ne _) t hUG (fun μ x => ?_) μ x
      exact (hUb i hi).2 μ x (by rw [hΩi]; trivial) (by rw [hΩi]; trivial)
  · have hΩi := hΩ' i (not_le.1 hij)
    refine ⟨fun μ ν x _ hP => ?_, fun μ x hx _ => ?_⟩
    · have h := hP.1; rw [hΩi] at h; exact absurd h (Set.notMem_empty _)
    · rw [hΩi] at hx; exact absurd hx (Set.notMem_empty _)

/-- **`U(rV) = rU(V)`** (the uniqueness in `thm:minimiser`(ii) and `lem:axial-representative`): for the sequences with
`Ω_1 = ⋯ = Ω_J = 𝕋`, a configuration `U` critical, in the axial gauge, and regular with a small constant, and an
isometry `r`, the configuration `U'` of the same class with the data of `rU` is `rU`; and the conditions of the transport
hold for `U`. -/
theorem axial_minimiser_iso {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) :
    ∃ (m R : ℕ) (a : ℝ), 0 < a ∧ ∀ S : SeqDom, S.L = R₀.L → m ≤ S.mM → R ≤ S.L ^ (S.mM - m) →
      10 * S.L ^ S.mM < S.L ^ S.mT → ∀ {J : ℕ}, J ≤ S.k → (∀ i ≤ J, S.Ω i = Set.univ) → (∀ i, J < i → S.Ω i = ∅) →
      ∀ U : Cfg[S], RegularField S hG U a → ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 S)), S.ef t ∈ S.TL J →
        P.IsoGood S J t U ∧
        (CriticalField S hG U → (∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p U) →
          ∀ V' : LBond S → GLN, (∀ c, V' c ∈ G.carrier) → RegularData S V' a → layerData S (P.config t U) = V' →
          ∀ U' : Cfg[S], U' ∈ DataFibre S G V' → RegularField S hG U' a → CriticalField S hG U' →
            (∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p U') → U' = P.config t U) := by
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hh : 1 ≤ hS R₀ := one_le_hS R₀ R₀.three_le_L
  obtain ⟨m, R, a, ha, hUniq⟩ := axial_critical_unique hG hGc hconn R₀
  obtain ⟨δ, hδ, hGood⟩ := bondIso_of_plaquettes G hGc (hS R₀) hh
  have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨m + 2, R, min a (δ / (R₀.L : ℝ) ^ (2 : ℕ)), lt_min ha (by positivity), ?_⟩
  intro S hSL hm hR h10 J hJ hΩ hΩ' U hU P t ht
  have hR' : R ≤ S.L ^ (S.mM - m) := hR.trans (Nat.pow_le_pow_right S.Lpos (by omega))
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    calc 2 * S.L ≤ S.L * S.L := Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
      _ = S.L ^ 2 := (sq _).symm
      _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos (by omega)
      _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
  have ha0 : 0 ≤ min a (δ / (R₀.L : ℝ) ^ (2 : ℕ)) := (lt_min ha (by positivity)).le
  have hsm : (S.L : ℝ) ^ (2 : ℕ) * min a (δ / (R₀.L : ℝ) ^ (2 : ℕ)) ≤ δ := by
    rw [hSL]
    calc (R₀.L : ℝ) ^ (2 : ℕ) * min a (δ / (R₀.L : ℝ) ^ (2 : ℕ))
        ≤ (R₀.L : ℝ) ^ (2 : ℕ) * (δ / (R₀.L : ℝ) ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = δ := by field_simp
  have hg : P.IsoGood S J t U := fun l hl y κ =>
    hGood S (hS_eq_of_L hSL) (by omega) hRM hJ U _ ha0 hsm hU.1 (fun μ ν x hμν => (hU.2 J hJ).1 μ ν x hμν (by
      rw [hΩ J le_rfl]; exact ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, Set.mem_univ _⟩)) P l hl _ y κ
  refine ⟨hg, fun hC hAx V' hV' hreg hdata U' hF' hU' hC' hAx' => ?_⟩
  have hd := P.isoData_full hJ hΩ hΩ' ht
  have hrU := P.regularField_iso hComplex hΩ hΩ' t hU
  exact hUniq S hSL (by omega) hR' h10 V' hV' (fun j μ ν x hx => (hreg j μ ν x hx).trans (min_le_left _ _)) _ _
    ⟨⟨hrU.1, hdata⟩, retained_regularField_mono hG S _ (min_le_left _ _) hrU,
      criticalField_config P hG hComplex S hd U hU.1 (P.seqIso_of_isoGood (by omega) hd hg) hC,
      P.axial_iso hJ hΩ hΩ' ht hg hAx⟩
    ⟨hF', retained_regularField_mono hG S _ (min_le_left _ _) hU', hC', hAx'⟩

end

end SignedPerm
end RetainedSmallField
end CoreLean

end
