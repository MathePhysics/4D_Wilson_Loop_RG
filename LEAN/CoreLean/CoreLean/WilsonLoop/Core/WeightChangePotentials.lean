module

public import CoreLean.WilsonLoop.Core.UncutWalks

@[expose] public section

/-!
# The change of the weights of the components as local terms

Core `lem:change-terms`(iv). The weights of the components are moved from the outer field `σ = A' + δ` to the outer variable `A'`; the change
`½Σ_𝒳(⟨A'_𝒳, 𝔨_𝒳 A'_𝒳⟩ - ⟨σ_𝒳, 𝔨_𝒳 σ_𝒳⟩)` is a sum of potentials, each formed with the kernels `K_ι(q)` of the uncut walks (`eq:walk-kernel`,
`lem:component-weight`(v)).

* `ActStep.weightData`: the sum of the kernels of the walks with the domain `Y`, applied to a function; `ActStep.weightData_eq`: it is the potential of the
  terms at the pair plus the uncut terms, so that the statements on both give its bound, its covariance, and its holomorphy.
* `ActStep.changePot`: the potentials `𝐖(Y; q, A', δ)`; `ActStep.sum_changePot`: their sum at the background; `ActStep.norm_changePot_le`:
  `eq:weight-change-terms`; `ActStep.changePot_gauge`, `ActStep.changePot_analytic`; `ActStep.changePot_eq_zero`: a potential vanishes unless `δ ≠ 0` at a
  bond which starts in `Y`.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (Sb : Set (Bd S n)) {κc : Type*} (comp : LBond (TT) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 (TT))))

/-- **The kernels of the uncut walks with the domain `Y`** (Core, `eq:walk-kernel`), applied to `f`: the sum of the terms at the quadruples `Ψ_ι`,
conjugated by the matrices `u_ι`. -/
def weightData (Ψ : A.outerI Sb → Quad (TT) N) (u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (f : LBond (TT) → Mat) (Y : Finset A.cubes.Idx) (c : LBond (TT)) : Mat :=
  ∑' ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y},
    Ad (u ι.1 (cm c)) (A.stayK Sb comp Yc (comp c) ι.1 (Ψ ι.1) (fun c' => Ad (u ι.1 (cm c'))⁻¹ (f c')) c)

/-- **The potentials `𝐖(Y; q, A', δ)`** of the change of the weights. -/
def changePot (Y : Finset A.cubes.Idx) (Ψ : A.outerI Sb → Quad (TT) N)
    (u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f δ : LBond (TT) → Mat) : ℂ :=
  1 / 2 * linPair δ (A.weightData Sb comp Yc Ψ u (f + δ)) Y + 1 / 2 * linPair f (A.weightData Sb comp Yc Ψ u δ) Y

variable {Sb} {comp Yc} {b : A.outerI Sb → ℝ}
  (hb : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR))
    (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.outerK Sb))
  {Y : Finset A.cubes.Idx} {Φ : Quad (TT) N} {Ψ : A.outerI Sb → Quad (TT) N}
  {u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε η : ℝ}

include hb

/-- The kernels at the pair are the terms of `S` which stay, at the pair itself, and the uncut terms. -/
theorem weightData_eq (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ) (h : A.IsUncut Sb Yc Y Φ Ψ u ε η)
    (f : LBond (TT) → Mat) (c : LBond (TT)) : A.weightData Sb comp Yc Ψ u f Y c =
      walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.stayK Sb comp Yc (comp c)) Y Φ f c - (2 : ℂ) • A.uncutData Sb comp Yc Φ Ψ u f Y c := by
  have h1 := walkPot_hasSum (g := A.cubes) (ρ := S.L ^ n) (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)) A.hRM A.hsep
    (by linarith only [F.δI_pos]) hΦ f c
  have h2 := (A.uncut_hasSum (comp := comp) hb hcx hε hη0 hη1 h (comp c) f c).hasSum
  unfold weightData uncutData
  rw [smul_smul, show (2 : ℂ) * -(1 / 2) = -1 by norm_num, neg_one_smul, sub_neg_eq_add]
  refine ((h1.add h2).congr_fun fun ι => ?_).tsum_eq
  unfold uncutTerm
  abel

/-- **The bound of the kernels** (`lem:component-weight`(v)), for data bounded by `t` on `Y`. -/
theorem norm_weightData_le (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ)
    (h : A.IsUncut Sb Yc Y Φ Ψ u ε η) {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * κ) ≤ F.δI * (S.L : ℝ) ^ S.mM) {f : LBond (TT) → Mat} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) (c : LBond (TT)) :
    ‖A.weightData Sb comp Yc Ψ u f Y c‖ ≤ countND F.RW * F.outerC (TT) CD *
      ((TT).toContSeq.c1 (1 / 2) (F.δI / 4) + 2 * (3 * η + ε) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8))) *
        Real.exp (45 * κ) * Real.exp (-(κ * A.cubes.linSize Y)) * t := by
  have hI := F.δI_pos
  have ha : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have h1 := norm_walkPot_le (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)) A.hRM A.hsep (by linarith only [hI]) A.last_region A.small_cubes
    (κ := κ) (ℓ := 0) hκ (by
      rw [A.side_cubes]
      have := mul_le_mul_of_nonneg_right hκM ha.le
      show 2 ^ 14 * (3 * κ) * sp S.L S.k n ≤ _
      linarith only [this]) (A.r1_of (by linarith only [hI]))
    (fun ι => Or.inr fun y y' => ((TT).dF_nonneg y y').trans (dF_le_dist (A.outerω Sb ι) y y')) hΦ ht0 ht c
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, show F.δI / 2 / 2 = F.δI / 4 by ring] at h1
  have h2 := A.norm_uncutData_le (comp := comp) hb hcx hε hη0 hη1 hΦ h hκ hκM ht0 ht c
  rw [A.weightData_eq hb hcx hε hη0 hη1 hΦ h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith only [h1, h2]

theorem weightData_isPlaced (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ)
    (h : ∀ Y' ⊆ Y, A.IsUncut Sb Yc Y' Φ Ψ u ε η) (f : LBond (TT) → Mat) : IsPlaced (A.weightData Sb comp Yc Ψ u f) Y := fun Y' hY' c hc => by
  by_contra hn
  have h1 : A.uncutData Sb comp Yc Φ Ψ u f Y' c = 0 := not_not.1 fun h0 => hn (A.uncutData_isPlaced hb hcx hε hη0 hη1 h f Y' hY' c h0)
  refine hc ?_
  rw [A.weightData_eq hb hcx hε hη0 hη1 (hΦ.mono (A.cubeSet_mono hY')) (h Y' hY'), h1, smul_zero, sub_zero]
  by_contra h2
  exact hn ⟨not_not.1 fun h' => h2 (congrFun (walkPot_of_not_isConn h' Φ f) c), not_not.1 fun h' => h2
    (walkPot_eq_zero (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)) A.hRM A.hsep (by linarith only [F.δI_pos])
      (hΦ.mono (A.cubeSet_mono hY')) f fun h => h' h.1)⟩

/-- **The bound of the change** (Core, `eq:weight-change-terms`): it is a multiple of `2t t_δ + t_δ²`. -/
theorem norm_changePot_le (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ)
    (h : ∀ Y' ⊆ Y, A.IsUncut Sb Yc Y' Φ Ψ u ε η) {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * (3 * (κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM) {f δ : LBond (TT) → Mat}
    (hfo : ∀ c ∉ A.outerSet Sb, f c = 0) (hδo : ∀ c ∉ A.outerSet Sb, δ c = 0) {t t' : ℝ} (ht0 : 0 ≤ t) (ht0' : 0 ≤ t')
    (ht : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖f c‖ ≤ t) (ht' : ∀ c, cm c ∈ cubeSet A.cubes Y → ‖δ c‖ ≤ t') :
    ‖A.changePot Sb comp Yc Y Ψ u f δ‖ ≤ 2 ^ 8 * (8 * ((S.L : ℝ) ^ S.mM) ^ 4) * (countND F.RW * F.outerC (TT) CD *
      ((TT).toContSeq.c1 (1 / 2) (F.δI / 4) + 2 * (3 * η + ε) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8))) * Real.exp (45 * (κ + 1))) *
        (2 * t * t' + t' ^ 2) * Real.exp (-(κ * A.cubes.linSize Y)) := by
  have hI := F.δI_pos
  have hB := majorant_nonneg hb
  have hND : 0 ≤ countND F.RW := by unfold countND; positivity
  have hc1 := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 8) (by norm_num) (by linarith only [hI])).le
  have hc2 := (c1_pos (TT) (α := 1 / 2) (δ := F.δI / 4) (by norm_num) (by linarith only [hI])).le
  set C := countND F.RW * F.outerC (TT) CD * ((TT).toContSeq.c1 (1 / 2) (F.δI / 4) + 2 * (3 * η + ε) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8))) *
    Real.exp (45 * (κ + 1)) with hCe
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ {g g' : LBond (TT) → Mat} {s s' : ℝ}, (∀ c ∉ A.outerSet Sb, g c = 0) → 0 ≤ s → 0 ≤ s' → (∀ c, cm c ∈ cubeSet A.cubes Y → ‖g c‖ ≤ s) →
      (∀ c, cm c ∈ cubeSet A.cubes Y → ‖g' c‖ ≤ s') → ‖linPair g (A.weightData Sb comp Yc Ψ u g') Y‖ ≤
        2 ^ 9 * (8 * ((S.L : ℝ) ^ S.mM) ^ 4) * (C * s') * s * Real.exp (-(κ * A.cubes.linSize Y)) := fun {g g' s s'} hg hs hs' hgs hgs' =>
    norm_linPair_le (by positivity) (A.card_bonds_le (Sb := bStarO S n \ Sb)) (A.weightData_isPlaced hb hcx hε hη0 hη1 hΦ h g') hg hs (by positivity) hgs
      fun c => (A.norm_weightData_le (comp := comp) hb hcx hε hη0 hη1 hΦ (h Y subset_rfl) (κ := κ + 1) (by linarith only [hκ]) hκM hs' hgs' c).trans
        (le_of_eq (by rw [hCe]; ring))
  have h1 := key (g' := f + δ) (s' := t + t') hδo ht0' (by positivity) ht' fun c hc => (norm_add_le _ _).trans (add_le_add (ht c hc) (ht' c hc))
  have h2 := key hfo ht0 ht0' ht ht'
  unfold changePot
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans (le_of_eq (by ring))

/-- **The invariance** under the simultaneous transformations of the pair, of `A'`, and of `δ`. -/
theorem changePot_gauge (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hΦ : A.AdmOn Y Φ)
    (h : A.IsUncut Sb Yc Y Φ Ψ u ε η) (v : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hv : ∀ x, v x ∈ G.complexified)
    (hΦv : A.AdmOn Y (Φ.gauge v)) (v' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hv' : ∀ ι x, v' ι x ∈ G.complexified)
    (h' : A.IsUncut Sb Yc Y (Φ.gauge v) (fun ι => (Ψ ι).gauge (v' ι)) (fun ι x => v x * u ι x * (v' ι x)⁻¹) ε η) (f δ : LBond (TT) → Mat) :
    A.changePot Sb comp Yc Y (fun ι => (Ψ ι).gauge (v' ι)) (fun ι x => v x * u ι x * (v' ι x)⁻¹) (fun c => Ad (v (cm c)) (f c))
      (fun c => Ad (v (cm c)) (δ c)) = A.changePot Sb comp Yc Y Ψ u f δ := by
  have key : ∀ (g : LBond (TT) → Mat) c, A.weightData Sb comp Yc (fun ι => (Ψ ι).gauge (v' ι)) (fun ι x => v x * u ι x * (v' ι x)⁻¹)
      (fun c => Ad (v (cm c)) (g c)) Y c = Ad (v (cm c)) (A.weightData Sb comp Yc Ψ u g Y c) := fun g c => by
    rw [A.weightData_eq hb hcx hε hη0 hη1 hΦv h', A.weightData_eq hb hcx hε hη0 hη1 hΦ h, Ad_sub, Ad_smul,
      walkPot_gauge (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)) A.hRM A.hsep (by linarith only [F.δI_pos]) hΦ v hv hΦv g c,
      A.uncutData_gauge hb (hΦ.mono A.uncutSet_subset) (fun ι X hι hX => (h ι X hι hX).1) v hv (hΦv.mono A.uncutSet_subset) v' hv' (fun ι X hι hX => (h' ι X hι hX).1) g c]
  have e : (fun c => Ad (v (cm c)) (f c)) + (fun c => Ad (v (cm c)) (δ c)) = fun c : LBond (TT) => Ad (v (cm c)) ((f + δ) c) :=
    funext fun c => (Ad_add _ _ _).symm
  unfold changePot
  rw [e, linPair_gauge v (key (f + δ)), linPair_gauge v (key δ)]

/-- **The holomorphy** along families of pairs, of quadruples `Ψ_ι`, of matrices `u_ι`, and of the two functions, on an open set. -/
theorem changePot_analytic (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {Pr : Type*} [NormedAddCommGroup Pr]
    [NormedSpace ℂ Pr] {𝓛 : Set Pr} (h𝓛 : IsOpen 𝓛) {U : Config N (SequenceAverages.N0 (TT))} {w : Pr → QuadCoord hG (S := TT)}
    {V : A.outerI Sb → Config N (SequenceAverages.N0 (TT))} {w' : A.outerI Sb → Pr → QuadCoord hG (S := TT)}
    {u : Pr → A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {f δ : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}
    (hw : ∀ l ∈ 𝓛, AnalyticAt ℂ w l) (hw' : ∀ ι, ∀ l ∈ 𝓛, AnalyticAt ℂ (w' ι) l) (hf : ∀ l ∈ 𝓛, AnalyticAt ℂ f l) (hδ : ∀ l ∈ 𝓛, AnalyticAt ℂ δ l)
    (hu : ∀ ι x, ∀ l ∈ 𝓛, AnalyticAt ℂ (fun l => ((u l ι x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) l ∧
      AnalyticAt ℂ (fun l => (((u l ι x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) l)
    (hΦ : ∀ l ∈ 𝓛, A.AdmOn Y (pt hG U (w l))) (h : ∀ l ∈ 𝓛, A.IsUncut Sb Yc Y (pt hG U (w l)) (fun ι => pt hG (V ι) (w' ι l)) (u l) ε η) {l₀ : Pr}
    (hl₀ : l₀ ∈ 𝓛) : AnalyticAt ℂ (fun l => A.changePot Sb comp Yc Y (fun ι => pt hG (V ι) (w' ι l)) (u l) (f l) (δ l)) l₀ := by
  have key : ∀ {g : Pr → LBond (TT) → Matrix (Fin N) (Fin N) ℂ}, (∀ l ∈ 𝓛, AnalyticAt ℂ g l) → ∀ c,
      AnalyticAt ℂ (fun l => A.weightData Sb comp Yc (fun ι => pt hG (V ι) (w' ι l)) (u l) (g l) Y c) l₀ := fun {g} hg c => by
    have hδ' : 0 < F.δI / 2 / 2 := by linarith only [F.δI_pos]
    have hst := A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)
    have h1 : AnalyticAt ℂ (fun l => walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.stayK Sb comp Yc (comp c)) Y (pt hG U (w l)) (g l) c) l₀ :=
      analyticAt_of_linear (T := fun Φ f => walkPot A.cubes (S.L ^ n) (A.outerω Sb) (A.stayK Sb comp Yc (comp c)) Y Φ f c)
        (𝒜 := {Φ | A.AdmOn Y Φ}) (fun Φ hΦ a f f' => congrFun (walkPot_add_smul hst A.hRM A.hsep hδ' hΦ a f f') c)
        (fun w₀ f hΦ => walkPot_analyticAt hst A.hRM hδ' A.loc U (liftQ hG w₀) f c (liftQ hG) (fun w => by rw [← map_add]; exact lieCQuad_liftQ hG _) hΦ)
        (hw l₀ hl₀) (hg l₀ hl₀) ((h𝓛.eventually_mem hl₀).mono hΦ)
    have h2 := (A.uncutData_analytic (comp := comp) hb hcx hε hη0 hη1 h𝓛 hw hw' hg hu hΦ h hl₀ c).fun_const_smul (c := (2 : ℂ))
    refine (h1.fun_sub h2).congr ((h𝓛.eventually_mem hl₀).mono fun l hl => ?_)
    exact (A.weightData_eq hb hcx hε hη0 hη1 (hΦ l hl) (h l hl) (g l) c).symm
  exact (analyticAt_const.fun_mul (linPair_analyticAt (P := fun l => A.weightData Sb comp Yc (fun ι => pt hG (V ι) (w' ι l)) (u l) (f l + δ l))
    (fun c => analyticAt_pi_iff.1 (hδ l₀ hl₀) c) (key fun l hl => (hf l hl).fun_add (hδ l hl)))).fun_add
    (analyticAt_const.fun_mul (linPair_analyticAt (P := fun l => A.weightData Sb comp Yc (fun ι => pt hG (V ι) (w' ι l)) (u l) (δ l))
      (fun c => analyticAt_pi_iff.1 (hf l₀ hl₀) c) (key hδ)))

omit hb in
/-- **The support**: a potential vanishes if `δ` does at the bonds which start in `Y`. -/
theorem changePot_eq_zero (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hΦ : A.AdmOn Y Φ) (h : ∀ Y' ⊆ Y, A.IsUncut Sb Yc Y' Φ Ψ u ε η) (f : LBond (TT) → Mat) {δ : LBond (TT) → Mat}
    (hδ : ∀ c, cm c ∈ cubeSet A.cubes Y → δ c = 0) : A.changePot Sb comp Yc Y Ψ u f δ = 0 := by
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have h1 : ∀ c, A.weightData Sb comp Yc Ψ u δ Y c = 0 := fun c => by
    refine norm_le_zero_iff.1 ((A.norm_weightData_le (comp := comp) hb hcx hε hη0 hη1 hΦ (h Y subset_rfl) (κ := 0) le_rfl (by
      have := F.δI_pos
      rw [mul_zero, mul_zero]; positivity) le_rfl (fun c hc => by rw [hδ c hc, norm_zero]) c).trans (mul_zero _).le)
  have h2 : ∀ c, ntr (δ c * A.weightData Sb comp Yc Ψ u (f + δ) Y c) = 0 := fun c => by
    by_cases hc : cm c ∈ cubeSet A.cubes Y
    · rw [hδ c hc, zero_mul]; simp [ntr]
    · rw [not_not.1 (mt (A.weightData_isPlaced hb hcx hε hη0 hη1 hΦ h (f + δ) Y subset_rfl c) fun h' => hc h'.2), mul_zero]; simp [ntr]
  unfold changePot linPair
  simp only [h1, h2, mul_zero, sum_const_zero, neg_zero, zero_add]
  simp [ntr]

/-- **The locality in the walks**: the potential reads the quadruples `Ψ_ι` and the matrices `u_ι` on the sets of the walks which stay. -/
theorem changePot_congr (hΦ : A.AdmOn Y Φ) (h : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X →
      Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    {Ψ' : A.outerI Sb → Quad (TT) N} {u' : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (eΨ : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → (Ψ ι).EqOn (Ψ' ι) (A.outerω Sb ι).X)
    (eu : ∀ ι X, (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y → (A.outerω Sb ι).X ⊆ Yc X → ∀ x ∈ (A.outerω Sb ι).X, u ι x = u' ι x)
    (f δ : LBond (TT) → Mat) : A.changePot Sb comp Yc Y Ψ u f δ = A.changePot Sb comp Yc Y Ψ' u' f δ := by
  have h1 : ∀ (g : LBond (TT) → Mat) c, A.weightData Sb comp Yc Ψ u g Y c = A.weightData Sb comp Yc Ψ' u' g Y c := fun g c =>
    tsum_congr fun ι => sub_left_injective (b := A.stayK Sb comp Yc (comp c) ι.1 Φ g c) (A.uncutTerm_congr hb (hΦ.mono A.uncutSet_subset) (comp c) ι.2 (h ι.1 _ ι.2)
      (Quad.EqOn.refl Φ _) (eΨ ι.1 _ ι.2) (eu ι.1 _ ι.2) (fun _ _ => rfl) c)
  unfold changePot linPair
  simp only [h1]

omit hb in
/-- A potential vanishes if `Y` is not a domain. -/
theorem changePot_of_not_isConn (hY : ¬ IsConn Y) (f δ : LBond (TT) → Mat) : A.changePot Sb comp Yc Y Ψ u f δ = 0 := by
  have h1 : ∀ (g : LBond (TT) → Mat) c, A.weightData Sb comp Yc Ψ u g Y c = 0 := fun g c => by
    haveI : IsEmpty {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y} := ⟨fun ι => hY (ι.2 ▸ (A.outerω Sb ι.1).isConn_dom)⟩
    exact tsum_empty
  unfold changePot linPair
  simp only [h1, mul_zero]
  simp [ntr]

omit hb in
/-- **The sum of the potentials at the background** (Core, `lem:change-terms`(iv)):
`Σ_Y 𝐖(Y) = ½Σ_𝒳(⟨A'_𝒳, 𝔨_𝒳 A'_𝒳⟩ - ⟨σ_𝒳, 𝔨_𝒳 σ_𝒳⟩)` with `σ = A' + δ`. -/
theorem sum_changePot {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (h : A.Bg Sb Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n)
    (hcx : G.carrier ≤ G.complexified) (hε : 0 ≤ ε) (hΨ : A.IsStayMove Sb Yc Φ Ψ ε) (f δ : LBond (TT) → Mat) :
    ∑ Y, A.changePot Sb comp Yc Y Ψ (fun _ _ => 1) f δ = 1 / 2 * (A.weightForm Sb comp Yc Ψ f - A.weightForm Sb comp Yc Ψ (f + δ)) := by
  have hI := F.δI_pos
  obtain ⟨b, hb⟩ := A.outer_family hγr hSb
  have hs : ∀ (g : LBond (TT) → Mat) c, Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) g c := fun g c =>
    ((Summable.of_norm_bounded ((hb.summable_termSize A.hsep (by linarith only [hI]) g c).mul_left ε) fun ι =>
        A.norm_stayK_sub_le hb hcx hε hΨ (comp c) ι g c).add
      (Summable.of_norm_bounded (hb.summable_termSize A.hsep (by linarith only [hI]) g c) fun ι =>
        (A.stay_isWalkFamily (comp := comp) (Yc := Yc) hb (comp c)).norm_apply_le A.hRM ι (h.good.1.mono (Set.subset_univ _)) g c)).congr
      fun ι => sub_add_cancel _ _
  have h1 : ∀ (g : LBond (TT) → Mat) c, ∑ Y, A.weightData Sb comp Yc Ψ (fun _ _ => 1) g Y c = ∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) g c := fun g c => by
    rw [← (hasSum_fintype _).unique ((hs g c).hasSum.tsum_fiberwise fun ι => (A.outerω Sb ι).dom A.cubes (S.L ^ n))]
    refine sum_congr rfl fun Y _ => tsum_congr fun ι => ?_
    simp only [Ad, inv_one, Units.val_one, one_mul, mul_one]
  have h2 : ∀ c, ∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) (f + δ) c =
      (∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c) + ∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) δ c := fun c => by
    rw [← (hs f c).tsum_add (hs δ c)]
    exact tsum_congr fun ι => by rw [map_add]; rfl
  unfold changePot weightForm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_linPair, sum_linPair, ← mul_add, ← neg_add, ← sum_add_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun c _ => ?_)
  rw [Finset.sum_apply, Finset.sum_apply, h1, h1, h2, Pi.add_apply, add_mul, mul_add, mul_add]
  simp only [ntr, Matrix.trace_add]
  ring

end ActStep

end CoreLean.WalkFamilies

end
