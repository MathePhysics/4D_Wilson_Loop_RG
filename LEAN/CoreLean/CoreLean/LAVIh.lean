module

public import CoreLean.LAVIa
public import CoreLean.LAVIc
public import CoreLean.LAVId
public import CoreLean.LAVIe
public import CoreLean.LAConsts
public import CoreLean.SecondEntry19
public import CoreLean.LAActionMap
public import CoreLean.PairTerms3

@[expose] public section

/-! # `prop:localised-action`(vi), the geometry of the data

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "the constituents of the first two kinds": "The set `X` lies in
`Λ_j ⊂ Ω_j`, and the points within the distance `R₁M₁a_j ⩽ Ma_n` of `X` lie in `Y^∼` (Definition
`def:localisation`)"; and the unit of the cubes of the walks in the step on the quadruples.
* `triple_domain_sub`: the domain `X` of a term `(j, X, z)` treated directly with `X̂ ⊂ Y` lies in `Ω_j` and in the set
  `Y^♯` of the cells of `Y`.
* `extSet_sub_tilde_centre`: the points within a distance less than the side of the cells of `π_n` of a subset of `Y^♯`
  lie in `Y^{♯∼}` (`mem_tilde_of_near`).
* `actCube_sub_centre`: the cube of an action term with `X̂' ⊂ Y` lies in `Y^♯`.
* `sp_le_L_bondUnit`: on the cubes `□` of the walks, `a_{j(□)} ⩽ L·a(b)` at the bonds of `□^{(9)}` (`aj_le_L_unit`),
  the unit hypothesis of `crit_pair_admissible` with `c_u = L`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Inst

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The domain of a term treated directly with `X̂ ⊂ Y`** lies in `Ω_j` and in `Y^♯`. -/
theorem triple_domain_sub (hmn : S.mM + n ≤ (TT).mT + (TT).k) {OD : RetainedSmallField.OldTermData S n}
    {Y : Finset (Tor (ellT (TT).L (TT).mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {z : Tor (ellT S.L S.mT)}
    (hτ : (RetainedSmallField.OldTerm.triple j X z).Mem OD) (hsub : hatCells S n mw hmw' hC hmn X ⊆ Y) :
    X ⊆ S.Ω j ∧ X ⊆ centreYc S n mw hmw' hC Y := by
  obtain ⟨hj1, hjn, -, hXl, -, hXΛ⟩ := hτ
  refine ⟨hXΛ.trans (OD.Λ_sub j hj1 hjn).2, ?_⟩
  have hXc : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM j) X := by
    have h0 := hXl.isCubeUnion
    rw [GridMaps.gridSide_eq_piSide] at h0
    exact h0
  have hmono : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) ⊆ centreYc S n mw hmw' hC Y :=
    fun x hx => by
      obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨c, hsub hc', hxc⟩
  exact fun y hy => hmono (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXc hy)

/-- **`Y^♯` is a union of cubes of `π_n`.** -/
theorem centreYc_isCubeUnion (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Y : Finset (Tor (ellT (TT).L (TT).mT))}
    (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) :
    RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
  rw [GridMaps.gridSide_eq_piSide]
  exact ⟨((Y : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))),
    fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩

/-- **The neighbourhood of a subset of `Y^♯`** of radius less than the side of the cells of `π_n` lies in `Y^{♯∼}`. -/
theorem extSet_sub_tilde_centre (hn : n ≤ S.k) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    {Y : Finset (Tor (ellT (TT).L (TT).mT))} (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    {X : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ centreYc S n mw hmw' hC Y) {d : ℝ}
    (hd : d < RetainedSmallField.gridSide S (S.L ^ S.mM) n) :
    RetainedSmallField.extSet S X d ⊆
      RetainedSmallField.tilde S (RetainedSmallField.gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) := by
  have hYcube := centreYc_isCubeUnion S n mw hmw' hC hmn hYL
  have hs := RetainedSmallField.gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := RetainedSmallField.ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  rintro p ⟨x, hx, hpx⟩
  exact RetainedSmallField.mem_tilde_of_near S hs hMpos hp hYcube (hX hx) (lt_of_le_of_lt hpx hd)

/-- **The cube of an action term with `X̂' ⊂ Y`** lies in `Y^♯`. -/
theorem actCube_sub_centre (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Y : Finset (Tor (ellT (TT).L (TT).mT))}
    {j : ℕ} {z : Site (SequenceAverages.N0 S)} (hsub : hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y) :
    ∀ y ∈ DirectAction.cubeX S.L j z, y ∈ RetainedSmallField.fineSet S (centreYc S n mw hmw' hC Y) := by
  intro y hy
  rw [← GridMaps.WGrid.fineSet_actCube S j z] at hy
  obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 (ef_mem_centreYc_hat S n mw hmw' hC hmn _ y
    (show (TT).ef y ∈ RetainedSmallField.actCube S j z from hy))
  exact mem_iUnion₂.2 ⟨c, hsub hc', hxc⟩

end Inst

/-- **The unit of the cubes of the walks**: `a_{j(□)} ⩽ L·a(b)` at the bonds of `□^{(9)}`. -/
theorem sp_le_L_bondUnit {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hx0 : x ∈ enl q 9) (hx1 : x + unit _ μ ∈ enl q 9) :
    sp S.L S.k q.1 ≤ (S.L : ℝ) * RetainedSmallField.bondUnit S μ x := by
  have h0 := aj_le_L_unit (RW := RW) hD hsz hq (Nat.zero_le RW) hx0
  have h1 := aj_le_L_unit (RW := RW) hD hsz hq (Nat.zero_le RW) hx1
  unfold RetainedSmallField.bondUnit
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min h0 h1

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

open RetainedSmallField SequenceOperators in
/-- **The constituents of the first two kinds at a pair with (a)–(c)** (`prop:localised-action`(vi), proof, "the
constituents of the first two kinds"): for a pair on `Y^♯` with (a) on `Y^{♯∼}` and (b), (c) on `Y^♯`, the restriction
to the domain `X` of a term treated directly with `X̂ ⊂ Y` is a representative of `𝔘^c_j(X; ½α₀, ½α₁)`
(`layer_term_rep`, the points within `R₁L^{m₁}a_j < L^{M}a_n` of `X` lying in `Y^{♯∼}`), and on the cube of an action
term with `X̂' ⊂ Y` the transports are at most `2` and the plaquettes at most `L²(√N t + 10n')(a₀/a_j)²`
(`layer_action_bounds`). -/
theorem vi_terms_data (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      27 ≤ S.R → Q.mc ≤ S.mM → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
      m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM → S.L ^ 2 ≤ S.L ^ S.mM →
    ∀ {n : ℕ}, n < S.k → ∀ (mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (hmn : S.mM + n ≤ (TT).mT + (TT).k) (OD : OldTermData S n) (Y : Finset (Tor (ellT (TT).L (TT).mT))),
      Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportNear S W →
    ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + n') ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → n' ≤ 1 / 512 →
    ∀ (U : Config N (SequenceAverages.N0 S)) (A' J : Form1 N (SequenceAverages.N0 S))
      (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)),
      -- (a)
      (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG
        (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)) U t →
      -- (b)
      (∀ μ x, A' μ x ∈ G.lieC) →
      WalkFamilies.FormBoundOn S (fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) U A' n' →
      -- (c)
      (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ μ ν x, K ν μ x = -K μ ν x) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      (∀ μ x, IsInteriorBond S (fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) μ x →
        J μ x = Ds2 (aC S) U K μ x + D0 (aC S) U ψ μ x + p μ x) →
      LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W) U Q.βd γ₀ K ψ p →
      -- the pair on `Y^♯`
    ∀ (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y))
      (Ux : SupportedConfig S (fineSet S (centreYc S n mw hmw' hC Y)) N)
      (Ax : XBonds S (centreYc S n mw hmw' hC Y) → Mat),
      (∀ b, Ux b = U b.val.1 b.val.2) → (∀ b, Ax b = A' b.val.1 b.val.2) → (∀ b, q.2 b = J b.val.1 b.val.2) →
      (∀ b, q.2 b ∈ G.lieC) → (∀ b, q.1 b = expU ((Complex.I * aC S) • Ax b) * Ux b) →
    ∀ α₀ α₁ : ℝ, Crm * (t + n') ≤ α₀ / 2 → n' ≤ α₁ / 2 → γ₀ ≤ α₀ / 2 →
      (∀ j X z, (OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
        X ⊆ centreYc S n mw hmw' hC Y ∧ PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2)
          (restrictPairTo S (centreYc S n mw hmw' hC Y) X q)
          (restrictRealTo S (centreYc S n mw hmw' hC Y) X Ux)
          (restrictFormTo S (centreYc S n mw hmw' hC Y) X Ax)) ∧
      (∀ j z, (OldTerm.pair j z).Mem OD → hatCells S n mw hmw' hC hmn (actCube S j z) ⊆ Y →
        (∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
          ∀ Z : Mat, ‖Ad (pairConfig S q μ y) Z‖ ≤ 2 * ‖Z‖) ∧
        ∀ μ ν y, μ ≠ ν → LatticePaths.PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
          hs (((plaq (pairConfig S q) μ ν y : Matˣ) : Mat) - 1) ≤
            (S.L : ℝ) ^ 2 * (Real.sqrt N * t + 10 * n') * (a0 S / ((S.L : ℝ) ^ j * a0 S)) ^ 2) := by
  obtain ⟨c₅, cdl, Crm, hc₅, hcdl, hCrm, hTR⟩ := layer_term_rep G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  refine ⟨c₅, cdl, Crm, hc₅, hcdl, hCrm, ?_⟩
  intro S Q hSL hSame hϱ h27 hmc hMQ hm1 hR1 hML n hn mw hmw' hC hmn OD Y hYL W hWn t n' γ₀ ht hn' hγ₀ hc5 hcd hsN hn5
    U A' J K ψ p hUG hB hA'G hb hKG hKs hψG hpG hJ hLS q Ux Ax hUx hAx hqJ hqG hrep α₀ α₁ hα₀ hα₁ hγα
  -- `Y^♯ ⊂ Y^{♯∼}`
  have hYt : centreYc S n mw hmw' hC Y ⊆ tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) :=
    (subset_extSet S _ le_rfl).trans
      (extSet_sub_tilde_centre S n mw hmw' hC hn.le hmn hYL subset_rfl (gridSide_pos S S.mM n))
  refine ⟨fun j X z hτ hsub => ?_, fun j z hτ hsub => ?_⟩
  · obtain ⟨hXΩ, hXY⟩ := triple_domain_sub S n mw hmw' hC hmn hτ hsub
    have hjn : j ≤ n := hτ.2.1
    -- `R₁L^{m₁} a_j < L^{M} a_n`
    have hx : R₁ * S.L ^ m₁ < S.L ^ S.mM := by
      have hy : 0 < S.L ^ S.mM := pow_pos S.Lpos _
      rcases Nat.eq_zero_or_pos (R₁ * S.L ^ m₁) with h0 | h0
      · omega
      · have : R₁ * S.L ^ m₁ < S.L * (R₁ * S.L ^ m₁) :=
          lt_mul_of_one_lt_left h0 (by have := S.three_le_L; omega)
        omega
    have hd : ((R₁ * S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k j < gridSide S (S.L ^ S.mM) n := by
      unfold gridSide
      calc ((R₁ * S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k j ≤ ((R₁ * S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k n :=
            mul_le_mul_of_nonneg_left (SeqDom.sp_mono S hjn) (by positivity)
        _ < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n :=
            mul_lt_mul_of_pos_right (by exact_mod_cast hx) (Lattices.sp_pos (k := S.k) S.Lpos n)
    -- the points within `R₁L^{m₁}a_j` of `X ⊂ Ω_j` lie in `W`: for `j = 1` within `Ma₁` of `Ω₁`, else in `Ω_{j−1} ⊂ Ω₁`
    have hj1 : 1 ≤ j := hτ.1
    have hnear : extSet S X (((R₁ * S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k j) ⊆ latSupport S W := fun y hy z hz => by
      rcases Nat.lt_or_ge j 2 with hj2 | hj2
      · obtain ⟨v, hv, hyv⟩ := hy
        obtain rfl : j = 1 := by omega
        refine hWn z v (hXΩ hv) ?_
        rw [hz]
        exact hyv.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hx.le) (Lattices.sp_pos (k := S.k) S.Lpos 1).le)
      · have hyΩ : y ∈ S.Ω (j - 1) := extSet_subset_Omega S (by omega) hXΩ (by
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          have e : sp S.L S.k (i + 1) = (S.L : ℝ) * sp S.L S.k i := by simp only [sp, pow_succ]; ring
          rw [e, Nat.add_sub_cancel, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos (k := S.k) S.Lpos i).le
          rw [mul_comm]
          exact_mod_cast hR1) hy
        refine hWn z y (S.Ω_anti (show 1 ≤ j - 1 by omega) hyΩ) ?_
        rw [hz, dist_self]
        exact (gridSide_pos S S.mM 1).le
    have hXW : X ⊆ (centreYc S n mw hmw' hC Y ∩ latSupport S W) := fun y hy => ⟨hXY hy, hnear (subset_extSet S X
      (mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos (k := S.k) S.Lpos j).le) hy)⟩
    exact ⟨hXY, hTR S Q hSL hSame hϱ h27 hmc hMQ hm1 hR1 ht hn' hγ₀ hc5 hcd hsN hn5 (centreYc S n mw hmw' hC Y ∩ latSupport S W)
      (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W) (centreYc S n mw hmw' hC Y) U A' J K ψ p
      hUG hB hA'G hb hKG hKs hψG hpG hJ hLS q Ux Ax hUx hAx hqJ hqG hrep (by omega) X hXΩ hXY hXW
      (fun y hy => ⟨extSet_sub_tilde_centre S n mw hmw' hC hn.le hmn hYL hXY hd hy, hnear hy⟩) (α₀ / 2) (α₁ / 2) (α₀ / 2) hα₀ hα₁ hγα⟩
  · have hcube := actCube_sub_centre S n mw hmw' hC hmn hsub
    have hcW : ∀ y ∈ DirectAction.cubeX S.L j z, S.ef y ∈ latSupport S W := fun y hy =>
      ef_mem_latSupport.2 (cubeX_sub_support S hn h27 hML hWn OD hτ hy)
    exact layer_action_bounds hG S hn h27 hML OD U hUG A' ht.le hn'.le (by linarith only [hn5]) hsN hn5 hB hb q Ux
      Ax hUx hAx hrep hτ (fun y hy => ⟨hcube y hy, hcW y hy⟩) (fun y hy => ⟨hYt (hcube y hy), hcW y hy⟩) hcube

open RetainedSmallField SequenceOperators in
/-- **The quadruple of a pair with (a)–(c) is admissible on `Y^♯`** (`prop:localised-action`(vi), proof, "the
quadruples"): (a) gives `eq:argument-regular` on `Y^{♯∼}` with the number `L³t` (`baseBounds_argument_regular`), so
Lemma `lem:argument-admissible`(ii) (`argument_admissible_ii_T`) makes `(𝐔, K, ψ, p'')` admissible for `𝔔_{ΓX}` on
`Y^♯`, and the quadruple of the restriction of the pair to `Y^♯` is admissible for `𝔔_X` there
(`repQuad_admissible_of_argument`). -/
theorem vi_quad_admissible (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
      2 ≤ S.R * S.L ^ S.mM →
    ∀ (mw RW : ℕ) (hmw' : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM →
      6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β βd : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube →
      ccube ≤ 1 / 48 → 0 < γ → 0 < β → β ≤ βd → βd < 1 →
    ∀ (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Y : Finset (Tor (ellT (TT).L (TT).mT))),
      Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S))
      (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
      (t n' γ₀ : ℝ), 0 ≤ t →
      (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, A' μ x ∈ G.lieC) → (∀ μ ν x, K ν μ x = -K μ ν x) →
      -- (a)
      RetainedBaseFieldBounds (S := S) hG
        (fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W)) U t →
      -- (b)
      WalkFamilies.FormBoundOn S (fineSet S (centreYc S n mw hmw' hC Y ∩ latSupport S W)) U A' n' →
      -- (c)
      LocalSizeAt (tilde S (gridSide S (S.L ^ S.mM) n) (centreYc S n mw hmw' hC Y) ∩ latSupport S W) U βd γ₀ K ψ p →
    ∀ (q : PairOn (N := N) S (centreYc S n mw hmw' hC Y))
      (Ux : SupportedConfig S (fineSet S (centreYc S n mw hmw' hC Y)) N)
      (Ax : XBonds S (centreYc S n mw hmw' hC Y) → Mat),
      (∀ b, Ux b = U b.val.1 b.val.2) → (∀ b, Ax b = A' b.val.1 b.val.2) →
      (∀ b, q.1 b = expU ((Complex.I * aC S) • Ax b) * Ux b) →
      ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * ((S.L : ℝ) ^ 3 * t) ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) *
        ((S.L : ℝ) ^ 3 * t) + (S.L : ℝ) ^ 2 * n' < cGam' →
      16 * (S.L : ℝ) ^ 3 * γ₀ < γ →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (repQuad S n mw hmw' hC q Ux K ψ p) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, hAA⟩ := argument_admissible_ii_T G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro S n hSL hn hΩ hmT hR2 mw RW hmw' hsz hm1 hC hM hR ΩD hD hWD ccube cE cGam cGam' γ β βd RX hcG0 hcG1 hcG2 hcE hc48
    hγ hβ hββ hβd hmn Y hYL W hWs U A' K ψ p t n' γ₀ ht hUG hA'G hK hB hb hLS q Ux Ax hUx hAx hrep h1 h2 h3
  have hreg := WalkFamilies.baseBounds_argument_regular hG S hR2 ht hB
  have h := (hAA S n hSL hn.le hΩ hmT mw RW hmw' hsz hm1 hC hM hR hD ccube cE cGam cGam' γ β βd RX hcG0 hcG1 hcG2 hcE
    hc48 hγ hβ hββ hβd (centreYc S n mw hmw' hC Y) (centreYc_isCubeUnion S n mw hmw' hC hmn hYL) W hWs U A' K ψ p
    ((S.L : ℝ) ^ 3 * t) n' γ₀ hUG hA'G hK hreg.1 hreg.2 hb
    (WalkFamilies.LocalSizeAt.mono (Set.inter_subset_inter_left _ Set.subset_union_left) (hβ.le.trans hββ) hLS) h1 h2 h3).1
  exact repQuad_admissible_of_argument S n mw hmw' hC G (hcG1.trans hcG2) hcE hWs U A' K ψ p q Ux Ax hUx hAx hrep h

end RetainedUnit
end CoreLean

end
