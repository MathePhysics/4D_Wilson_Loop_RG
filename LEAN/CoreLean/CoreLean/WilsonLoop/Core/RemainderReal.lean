module

public import CoreLean.MW2f3a
public import CoreLean.WilsonLoop.Core.ConeAveragesCongr
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.StarEquivariant

/-!
# The remainder of the averages at a layer bond commutes with the adjoint

At a unitary configuration `V` with small curvature on the box of a layer bond `c`, the remainder
`𝒞(V; A)(c)` of the averages (Core `eq:composite-linear-part`) satisfies
`𝒞(V; A*)(c) = 𝒞(V; A)(c)*` for small `A`, where `*` is the adjoint of the values, and the
second-order part `𝖢^{(2)}(V; A, B)(c)` is Hermitian for Hermitian `A`, `B`.  This is the reality of
the averages which Core `lem:real-walk-families`(ii) and the uniqueness in Core
`prop:triple-fixed-points` use at one row.

## Main definitions

* `IsRealRemainderAt S V c`: the two properties at the bond `c`.
* `IsRealCone U j μ y`: the logarithms in the cone of a bond are defined and real.

## Main statements

* `IsRealCone.congr`, `IsRealCone.gauge`: the locality of the condition and its invariance under
  unitary gauge transformations.
* `IsRealCone.Bseq_star`, `IsRealCone.isRealRemainderAt`: the averages commute with the adjoint at a
  bond with a real cone.
* `exists_isRealRemainderAt`: for a small curvature on the box of `c`.

## Implementation notes

* The group is the full unitary group: its Lie algebra is the space of the Hermitian matrices, and
  its set of matrices is closed.  A subgroup `G` is not assumed closed; at a use the values in `𝔤`
  are the Hermitian values in `𝔤ᶜ`.
* `WalkLocal.retained_landau_QGoodLie_of_plaquettes_on` asks for the curvature on the boxes of all
  the layer bonds.  Here the bound is on the box of `c` only, as needed for the bonds of `Z(σ)`,
  with the same gauge and the same logarithms.
* No statement asks for the size `4h + 4 ≤ nn l` of the last lattice `l = k`, which upstream's
  `Bseq_joint_analyticAt`, `Bseq_gauge_chart` and `retained_landau_remMap_lie_real_ray` assume and
  which fails for `m_T = 1`: the averages of scale at most `k` read only the levels `l < k`.

## References

Core `eq:composite-linear-part`, `def:relative-average-order`, `def:landau-operators`(iii),
`lem:real-walk-families`(ii).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages RelativeAverage
  SFLocality SFBounds SFBox SmallFieldBlocks BlockFormDirichlet.LayerBump BlockHolonomies WalkLocal
  WalkFamilies RetainedUnit LocalLevels

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The averages at the layer bond `c` are real at `V`** (Core `lem:real-walk-families`(ii)): the
remainder commutes with the adjoint near `0` and the second-order part preserves the Hermitian
forms. -/
structure IsRealRemainderAt (S : SeqDom) (V : Config N (SequenceAverages.N0 S)) (c : LBond S) :
    Prop where
  /-- `𝒞(V; A*)(c) = 𝒞(V; A)(c)*` for small `A`. -/
  remainder_star : ∀ᶠ A : Form1 N (SequenceAverages.N0 S) in 𝓝 0,
    RemainderLink.Cseq S (fun _ ↦ True) logM V c (star A) =
      star (RemainderLink.Cseq S (fun _ ↦ True) logM V c A)
  /-- `𝖢^{(2)}(V; A, B)(c)` is Hermitian for Hermitian `A` and `B`. -/
  quadratic_star : ∀ A B : Form1 N (SequenceAverages.N0 S), star A = A → star B = B →
    star (C2 S (fun _ ↦ True) logM V A B c) = C2 S (fun _ ↦ True) logM V A B c

omit [NeZero N] in
/-- The Lie algebra of the full unitary group is the space of the Hermitian matrices. -/
theorem mem_lie_unitaryGauge_iff {X : Mat} : X ∈ (unitaryGauge (N := N)).lie ↔ star X = X :=
  ⟨fun h ↦ h.1, herm_mem_lie_unitaryGauge⟩

/-! ### The conditions on the logarithms in a cone -/

section Levels

variable {h m k : ℕ}

omit [NeZero N] in
/-- Configurations which agree on the cone of a bond have the same average there
(`SFLocality.Mpow_local`, with no condition on the size of the last lattice). -/
theorem Mpow_eq_of_coneB {U V : Config N (nn h m k 0)} :
    ∀ j ≤ k, ∀ μ y, ConeB h m k (fun i x ↦ U i x = V i x) j μ y →
      Mpow h m k (fun _ ↦ True) logM U j μ y = Mpow h m k (fun _ ↦ True) logM V j μ y
  | 0, _, _, _, hy => hy
  | j + 1, hj, μ, y, hy => by
    change Mcfg h m k _ _ j (Mpow h m k _ _ U j) μ y = Mcfg h m k _ _ j (Mpow h m k _ _ V j) μ y
    rw [Mcfg_LogM, Mcfg_LogM]
    exact avgM_local (four_mul_add_two_le_nn h m k j hj) fun ν z h₁ h₂ ↦
      Mpow_eq_of_coneB j (by omega) ν z (hy ν z ⟨h₁, h₂⟩)

/-- **The logarithms in the cone of a bond are defined and real**: `SFCov.QGood1` and
`QLie.QGoodLie` for the unitary group. -/
def IsRealCone (U : Config N (nn h m k 0)) (j : ℕ) (μ : Fin 4) (y : Site (nn h m k j)) : Prop :=
  SFCov.QGood1 h m k U j μ y ∧ QLie.QGoodLie unitaryGauge h m k U j μ y

omit [NeZero N] in
/-- The condition at a bond reads the configuration on the cone of the bond. -/
theorem IsRealCone.congr {U V : Config N (nn h m k 0)} :
    ∀ j ≤ k, ∀ μ y, ConeB h m k (fun i x ↦ U i x = V i x) j μ y →
      IsRealCone U j μ y → IsRealCone V j μ y
  | 0, _, _, _, _, _ => ⟨trivial, trivial⟩
  | j + 1, hj, μ, y, hy, ⟨⟨h₀, h₁, hloop, hrec⟩, hray, hrec'⟩ => by
    have hn := four_mul_add_two_le_nn h m k j hj
    have hE ν x (hx : BoxBond (up h m k j y) h μ ν x) :=
      Mpow_eq_of_coneB j (by omega) ν x (hy ν x hx)
    have ih ν x (hx : BoxBond (up h m k j y) h μ ν x) :=
      IsRealCone.congr j (by omega) ν x (hy ν x hx) ⟨hrec ν x hx, hrec' ν x hx.1 hx.2⟩
    refine ⟨⟨?_, ?_, (loopsGood_local hn fun ν x hx hx' ↦ hE ν x ⟨hx, hx'⟩).1 hloop,
      fun ν x hx ↦ (ih ν x hx).1⟩, fun B hB ↦ ?_, fun ν x hx hx' ↦ (ih ν x ⟨hx, hx'⟩).2⟩
    · exact (goodAt_local hn fun ν x hx hx' ↦ hE ν x ⟨Or.inl hx, Or.inl hx'⟩).1 h₀
    · exact (goodAt_local hn fun ν x hx hx' ↦
        hE ν x ⟨Or.inr (bp_of_bm_plus hn hx), Or.inr (bp_of_bm_plus hn hx')⟩).1 h₁
    · filter_upwards [hray B hB] with t ht
      rwa [← relLog_congr hn hE fun _ _ _ ↦ rfl]

omit [NeZero N] in
/-- The condition is invariant under unitary gauge transformations. -/
theorem IsRealCone.gauge {U : Config N (nn h m k 0)}
    {u : Site (nn h m k 0) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∀ j ≤ k, ∀ μ y, IsRealCone U j μ y → IsRealCone (U.gauge u) j μ y
  | 0, _, _, _, _ => ⟨trivial, trivial⟩
  | j + 1, hj, μ, y, ⟨hgood, hray, hrec'⟩ => by
    have hgood' := SFCov.QGood1_gauge_unitary U u hu _ hj μ y hgood
    refine ⟨hgood', fun B hB ↦ ?_, fun ν x hx hx' ↦ (IsRealCone.gauge hu j (by omega) ν x
      ⟨hgood.2.2.2 ν x ⟨hx, hx'⟩, hrec' ν x hx hx'⟩).2⟩
    obtain ⟨hg₀, hg₁, -, -⟩ := hgood'
    rw [SFCov.Mpow_gauge h m k U u j (by omega)] at hg₀ hg₁ ⊢
    set w := u ∘ SFCov.ups h m k j
    have hw x : (w x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := hu _
    set B' : Form1 N (nn h m k j) := AdF w⁻¹ B
    have hB' ν x : B' ν x ∈ (unitaryGauge (N := N)).lie :=
      GaugeGroup.Ad_mem_lie
        (inv_mem (show w x ∈ (unitaryGauge (N := N)).carrier from hw x)) (hB ν x)
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ) • B') (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) • B').tendsto' _ _ (by simp)
    filter_upwards [hray B' hB', ht.eventually (relLog_gauge_eventually_chart w hgood.1 hgood.2.1
      hg₀ hg₁)] with t h₁ h₂
    have e : AdF w ((t : ℂ) • B') = (t : ℂ) • B := by
      funext ν x
      simp only [AdF, B', Pi.smul_apply, Ad_smul, Pi.inv_apply]
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    rw [e] at h₂
    rw [h₂]
    exact GaugeGroup.Ad_mem_lie (show w _ ∈ (unitaryGauge (N := N)).carrier from hw _) h₁

omit [NeZero N] in
/-- `B₀ ↦ B^{(j)}` is analytic at `0` at a bond whose cone satisfies `SFCov.QGood1`. -/
theorem Bseq_analyticAt_of_good {U : Config N (nn h m k 0)} {j : ℕ} (hj : j ≤ k) {μ : Fin 4}
    {y : Site (nn h m k j)} (hg : SFCov.QGood1 h m k U j μ y) :
    AnalyticAt ℂ (fun B₀ ↦ Bseq h m k (fun _ ↦ True) logM U B₀ j μ y) 0 :=
  LocalLevels.Bseq_comp_analyticAt h m k _ _ U (fun l ↦ {b | SFCov.QGood1 h m k U l b.1 b.2}) k
    le_rfl (fun _ _ _ _ hy ρ z hz hz' ↦ hy.2.2.2 ρ z ⟨hz, hz'⟩)
    (fun _ _ _ _ hy ↦ relLog_analyticAt hy.1 hy.2.1 hy.2.2.1) j hj μ y hg

omit [NeZero N] in
/-- **`B^{(j)}(U; B₀*) = B^{(j)}(U; B₀)*` for small `B₀`** at a bond with a real cone (Core
`def:relative-average-order`). -/
theorem IsRealCone.Bseq_star {U : Config N (nn h m k 0)} :
    ∀ j ≤ k, ∀ μ y, IsRealCone U j μ y → ∀ᶠ B₀ : Form1 N (nn h m k 0) in 𝓝 0,
      Bseq h m k (fun _ ↦ True) logM U (star B₀) j μ y =
        star (Bseq h m k (fun _ ↦ True) logM U B₀ j μ y)
  | 0, _, _, _, _ => Eventually.of_forall fun _ ↦ rfl
  | j + 1, hj, μ, y, ⟨⟨h₀, h₁, hloop, hrec⟩, hray, hrec'⟩ => by
    classical
    have hn := four_mul_add_two_le_nn h m k j hj
    have hstep := (relLog_analyticAt h₀ h₁ hloop).eventually_map_star fun B hB ↦
      (hray B fun ν x ↦ mem_lie_unitaryGauge_iff.2 (congrFun₂ hB ν x)).mono fun t ht ↦
        mem_lie_unitaryGauge_iff.1 ht
    have hprev : ∀ᶠ B₀ : Form1 N (nn h m k 0) in 𝓝 0, ∀ ν x,
        BoxBond (up h m k j y) h μ ν x → Bseq h m k (fun _ ↦ True) logM U (star B₀) j ν x =
          star (Bseq h m k (fun _ ↦ True) logM U B₀ j ν x) := by
      refine eventually_all.2 fun ν ↦ eventually_all.2 fun x ↦ ?_
      by_cases hx : BoxBond (up h m k j y) h μ ν x
      · filter_upwards [IsRealCone.Bseq_star j (by omega) ν x
          ⟨hrec ν x hx, hrec' ν x hx.1 hx.2⟩] with B₀ hB₀ _ using hB₀
      · exact Eventually.of_forall fun _ h ↦ absurd h hx
    filter_upwards [hprev, (restrictF_Bseq_tendsto h m k U j (up h m k j y) μ fun ν x hx hx' ↦
      Bseq_analyticAt_of_good (by omega) (hrec ν x ⟨hx, hx'⟩)).eventually hstep] with B₀ hB₀ hs
    change relLog _ _ _ _ _ = star (relLog _ _ _ _ _)
    rw [relLog_restrict hn (B := Bseq h m k (fun _ ↦ True) logM U B₀ j), ← hs]
    refine relLog_congr hn (fun _ _ _ ↦ rfl) fun ν x hx ↦ ?_
    rw [hB₀ ν x hx]
    exact congrArg star (restrictF_box_apply _ hx).symm

end Levels

/-! ### The remainder at a layer bond -/

/-- The averages are real at `c` when the cone of `c` is real. -/
theorem IsRealCone.isRealRemainderAt {V : Config N (SequenceAverages.N0 S)} {c : LBond S}
    (h : IsRealCone (h := hS S) (m := S.mT) (k := S.k) V c.scale c.1.2.2
      (crd S c.scale c.1.2.1)) : IsRealRemainderAt S V c := by
  have hGc := unitaryGauge_isClosed (N := N)
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  have hs : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A) 0 :=
    analyticAt_id.fun_const_smul (c := aC S)
  have hAn : AnalyticAt ℂ (remMap S (fun _ ↦ True) logM V c) 0 :=
    (Bseq_analyticAt_of_good c.2.1 h.1).comp_of_eq hs (smul_zero _)
  have hlie {A : Form1 N (SequenceAverages.N0 S)} (hA : star A = A) (i x) :
      A i x ∈ (unitaryGauge (N := N)).lie :=
    mem_lie_unitaryGauge_iff.2 (congrFun₂ hA i x)
  have hrem : ∀ᶠ A : Form1 N (SequenceAverages.N0 S) in 𝓝 0,
      remMap S (fun _ ↦ True) logM V c (star A) = star (remMap S (fun _ ↦ True) logM V c A) := by
    have ht : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) ↦ aC S • A) (𝓝 0) (𝓝 0) :=
      (continuous_const_smul (aC S)).tendsto' _ _ (smul_zero _)
    filter_upwards [ht.eventually (IsRealCone.Bseq_star _ c.2.1 _ _ h)] with A hA
    refine Eq.trans ?_ hA
    rw [star_smul, show star (aC S) = aC S from Complex.conj_ofReal _]
    rfl
  have hray (A : Form1 N (SequenceAverages.N0 S))
      (hA : ∀ i x, A i x ∈ (unitaryGauge (N := N)).lie) :
      ∀ᶠ t : ℝ in 𝓝 0, remMap S (fun _ ↦ True) logM V c ((t : ℂ) • A) ∈
        (unitaryGauge (N := N)).lie := by
    have hA' : star A = A := funext₂ fun i x ↦ mem_lie_unitaryGauge_iff.1 (hA i x)
    have ht : Tendsto (fun t : ℝ ↦ (t : ℂ) • A) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) • A).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually hrem] with t h
    rw [star_smul, hA', Complex.star_def, Complex.conj_ofReal] at h
    exact mem_lie_unitaryGauge_iff.2 h.symm
  refine ⟨?_, fun A B hA hB ↦ mem_lie_unitaryGauge_iff.1
    (retained_landau_C2_mem_lie_of_real_rays hG hGc V c hAn hray A B (hlie hA) (hlie hB))⟩
  refine AnalyticAt.eventually_map_star
    (hAn.sub ((RemainderLink.Lseq S (fun _ ↦ True) logM V c).analyticAt 0)) fun A hA ↦ ?_
  filter_upwards [hray A (hlie hA)] with t ht
  refine mem_lie_unitaryGauge_iff.1 (hG.sub_mem ht ?_)
  exact GaugeGroup.smul_mem_lie _ (QLie.Qcomp_mem_lie hG hGc V (fun i x ↦
    GaugeGroup.smul_mem_lie _ (hlie hA i x) t) _ c.2.1 _ _ h.2) c.ac

/-- **The averages at a layer bond are real where the curvature is small on its box** (Core
`lem:real-walk-families`(ii)): the threshold depends on `L` and `N` only, and the bond of a fine
layer needs no bound. -/
theorem exists_isRealRemainderAt (N : ℕ) [NeZero N] (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : SeqDom, S.L = L →
      ∀ V : Config N (SequenceAverages.N0 S),
      (∀ μ x, (V μ x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      ∀ c : LBond S, (0 < c.scale → PlaqBoundHS V (rowBox S c)
        (ε₀ * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2)) → IsRealRemainderAt S V c := by
  have hGc := unitaryGauge_isClosed (N := N)
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨d₁, hd₁, hGood⟩ := SFBounds.QGood1_of_region_active ((L - 1) / 2) (by omega)
    unitaryGauge hGc (NeZero.pos N)
  obtain ⟨d₂, hd₂, hReal⟩ := QGoodLie_of_region_active ((L - 1) / 2) (by omega) unitaryGauge hGc
    (NeZero.pos N) hG
  obtain ⟨r, hr, hLog⟩ := exp_lie_of_mem (N := N) unitaryGauge hGc
  set K : ℝ := 19 * √N * (L : ℝ) ^ 2 with hK
  have hK₀ : 0 ≤ K := by positivity
  set m := min (min d₁ (d₂ / 2)) (min r (1 / 32)) with hm
  have hm₀ : 0 < m := by positivity
  refine ⟨m / (K + 1), by positivity, fun S hSL V hV c hP ↦ ?_⟩
  have hn := retainedAverage_active_level_size S
  rcases Nat.eq_zero_or_pos c.scale with hc | hc
  · refine IsRealCone.isRealRemainderAt ?_
    obtain ⟨⟨j, y, i⟩, hLayer⟩ := c
    obtain rfl : j = 0 := hc
    exact ⟨trivial, trivial⟩
  set εp := m / (K + 1)
  have hεp : 0 ≤ εp := by positivity
  have hKp : K * εp ≤ m := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hsmall : 12 * √N * (S.L : ℝ) ^ 2 * εp ≤ 1 / 4 := by
    have h : K * εp ≤ 1 / 32 := hKp.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hK, ← hSL] at h
    nlinarith only [h, show 0 ≤ √N * (S.L : ℝ) ^ 2 * εp by positivity]
  obtain ⟨u, hu, hlogs⟩ := rowBox_gauge_logs_on_box (G := unitaryGauge) S V hV hεp hsmall c hc
    (hP hc)
  obtain ⟨X, hX, hX₀, hXn⟩ := exists_config_log_of_box S (rowIndex_mem S c) (V.gauge u)
    (ε := K * εp) fun e he ↦ by
      obtain ⟨_, he₀, he₁⟩ := Finset.mem_filter.mp he
      obtain ⟨Y, hY, hYn⟩ := hlogs ⟨e.1, e.2, true⟩ (Xc_subset_rowBox S c he₀)
        (Xc_subset_rowBox S c he₁)
      exact ⟨Y, hY, by simpa only [hK, hSL] using hYn⟩
  have hε : 0 ≤ K * εp := by positivity
  have hXlie (i x) : X i x ∈ (unitaryGauge (N := N)).lie := by
    by_cases he : (x, i) ∈ Bq S c.scale (initialFine S c) c.1.2.2
    · obtain ⟨heq, hbound⟩ := hX (x, i) he
      have hL' : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      refine hLog (X i x) (hbound.trans ?_) ?_
      · exact (mul_le_of_le_one_right hε (inv_le_one_of_one_le₀ (one_le_pow₀ hL'))).trans
          (hKp.trans ((min_le_right _ _).trans (min_le_left _ _)))
      · change cfgX X i x ∈ (unitaryGauge (N := N)).carrier
        rw [← heq]
        exact mul_mem (mul_mem (hu x) (hV i x)) (inv_mem (hu _))
    · rw [hX₀ (x, i) he]
      exact GaugeGroup.zero_mem_lie _
  have hhS : hS S = (L - 1) / 2 := by simp [hS, hSL]
  have h₁ := hGood S hhS hn (rowIndex_mem S c) hε
    (hKp.trans ((min_le_left _ _).trans (min_le_left _ _))) hXn
  have h₂ := hReal S hhS hn (rowIndex_mem S c) hε
    ((hKp.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (by linarith)) hXlie hXn
  have hcone := coneB_Xc_active S hn (P := fun i x ↦ cfgX X i x = (V.gauge u) i x)
    (rowIndex_mem S c) fun i x hx hx' ↦
      ((hX (x, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx'⟩)).1).symm
  change SFCov.QGood1 (hS S) S.mT S.k (cfgX X) c.scale c.1.2.2
    (crd S c.scale (S.ef (initialFine S c))) at h₁
  change QLie.QGoodLie _ (hS S) S.mT S.k (cfgX X) c.scale c.1.2.2
    (crd S c.scale (S.ef (initialFine S c))) at h₂
  rw [ef_initialFine S c] at h₁ h₂ hcone
  have hback : (V.gauge u).gauge (fun x ↦ (u x)⁻¹) = V := by
    funext i x
    simp only [Config.gauge, inv_inv]
    group
  have hcone' := IsRealCone.gauge (u := fun x ↦ (u x)⁻¹)
    (fun x ↦ unitaryGauge.unitary _ (inv_mem (hu x))) _ c.2.1 _ _
    (IsRealCone.congr _ c.2.1 _ _ hcone ⟨h₁, h₂⟩)
  rw [hback] at hcone'
  exact hcone'.isRealRemainderAt

end CoreLean.WilsonLoop
