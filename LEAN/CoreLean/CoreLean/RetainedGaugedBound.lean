import CoreLean.RetainedAxialRepresentative
import CoreLean.RetainedAdmissibleSiteFactor
import CoreLean.RetainedMovedMeanTransport
import CoreLean.MovedTransports

/-! The gauged-move bound on a retained determining block. -/

namespace CoreLean.RetainedGaugedBound

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage BlockPaths PairConcrete
  RetainedGauge RetainedInteriorParentChain RetainedMovedMeanTransport
  RegularAverages AverageHolo NormedSpace Set AxialReference RetainedCloseTransports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- The reference axial equations along the chains of one determining block. -/
def AxialOnBlock (S : SeqDom) (p : BPt S) (U : Cfg[S]) : Prop :=
  ∀ j < p.val.1, ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    transportFromParent S .mean U j x = 1

/-- The manuscript's fine-field hypotheses use only the bonds and
plaquettes in this determining block. -/
def GaugedMoveBoundAt (G : GaugeGroup N) (h : ℕ) (δ C₂ : ℝ) : Prop :=
  ∀ (S : SeqDom), hS S = h → ∀ (p : BPt S) (U : Cfg[S]) (A : Forms[S]) (α Amax : ℝ),
    let a := sp S.L S.k p.val.1
    let W := AverageHolo.moveC U (aC S • A)
    let D := S.ef ⁻¹' S.Δy p.val
    IsGField G U → AxialOnBlock S p U → 0 ≤ α → α ≤ δ → 0 ≤ Amax → a * Amax ≤ δ →
    (∀ μ ν x, μ ≠ ν → PlaqIn D μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / a) ^ 2) →
    (∀ μ x, x ∈ D → x + unit _ μ ∈ D → A μ x ∈ G.lieC ∧ ‖A μ x‖ ≤ Amax) →
    ∀ n ≤ p.val.1, ∀ x : Level[S,n], levelPoint S n x ∈ S.Δy p.val →
      ‖(admissibleTransformation S .mean U W (liftSite[S] n x) : Mat) - 1‖ ≤
        (2 ^ 16 + 4 * C₂) * (a * Amax)

def transportSize (S : SeqDom) (p : BPt S) (ε : ℝ) (j : ℕ) : ℝ :=
  2 ^ 12 * ((S.L : ℝ) ^ (j + 1) / (S.L : ℝ) ^ p.val.1) * ε

/-- The local transport and site-factor estimates feeding the chain product. -/
structure GaugedMoveChainData (S : SeqDom) (p : BPt S) (U W : Cfg[S]) (ε C₂ : ℝ) : Prop where
  covariant : ∀ j < p.val.1, ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    let F := admissibleFactorData S .mean U W j
    BlockTransportGaugeDomain .mean F.1 F.2 (embedSite[S] j (parent S j x)) (hS S)
  transport : ∀ j < p.val.1, ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    let F := admissibleFactorData S .mean U W j
    let z := embedSite[S] j (parent S j x)
    let t := blockTransport .mean F.1 z (hS S) (parentCoordinate S j x)
    ∃ T : Mat, t = expU (Complex.I • T) ∧ ‖T‖ ≤ transportSize S p ε j
  step : ∀ j < p.val.1, ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    let F := admissibleFactorData S .mean U W j
    ∃ V : Mat, admissibleStepFactor S .mean U j F.1 (parent S j x) = expU (Complex.I • V) ∧
      ‖V‖ ≤ transportSize S p ε j
  factor : ∀ j ≤ p.val.1, ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    ∃ Z : Mat, (admissibleFactorData S .mean U W j).2 x = expU (Complex.I • Z) ∧
      ‖Z‖ ≤ C₂ * ε

private theorem gaugedMove_step (S : SeqDom) (p : BPt S) (U W : Cfg[S])
    {ε C₂ : ℝ} (hAx : AxialOnBlock S p U) (hData : GaugedMoveChainData S p U W ε C₂)
    {j : ℕ} (hj : j < p.val.1) (x : Level[S,j]) (hx : levelPoint S j x ∈ S.Δy p.val) :
    let g := admissibleBlockRepresentative S .mean U W p
    let F := admissibleFactorData S .mean U W j
    let y := parent S j x
    let t := blockTransport .mean F.1 (embedSite[S] j y) (hS S) (parentCoordinate S j x)
    g j x * F.2 x =
      (g (j + 1) y * (admissibleFactorData S .mean U W (j + 1)).2 y) *
        (admissibleStepFactor S .mean U j F.1 y)⁻¹ * t := by
  intro g F y t
  let z := embedSite[S] j y
  have hChild : ofs z (offP (hS S) (parentCoordinate S j x)) = x :=
    (parentCoordinate_eq_ofs S (hj.trans_le p.property.1) x).symm
  have hg : g j x = g (j + 1) y * transportFromParent S .mean W j x := by
    unfold g admissibleBlockRepresentative
    rw [Axial.rep_of_lt hj, hAx j hj x hx, _root_.inv_one, one_mul]
  have hCov := blockTransport_gauge .mean F.1 F.2 z (hS S) (parentCoordinate S j x)
    (hData.covariant j hj x hx)
  rw [hChild] at hCov
  have hW : transportFromParent S .mean W j x = F.2 z * t * (F.2 x)⁻¹ := by
    unfold transportFromParent
    rw [averaged_eq_gauge_factorData S .mean U W j (hj.trans_le p.property.1).le]
    exact hCov
  have hFactor : (admissibleFactorData S .mean U W (j + 1)).2 y =
      F.2 z * admissibleStepFactor S .mean U j F.1 y := rfl
  rw [hg, hW, hFactor]
  group

private theorem shifted_transportSize (S : SeqDom) (p : BPt S) (ε : ℝ) {n : ℕ}
    (hn : n ≤ p.val.1) (r : ℕ) :
    transportSize S p ε (n + r) =
      2 ^ 12 * ((S.L : ℝ) ^ (r + 1) / (S.L : ℝ) ^ (p.val.1 - n)) * ε := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  have e : p.val.1 = n + (p.val.1 - n) := by omega
  have e' : (S.L : ℝ) ^ p.val.1 = (S.L : ℝ) ^ n * (S.L : ℝ) ^ (p.val.1 - n) :=
    (congrArg (fun j : ℕ => (S.L : ℝ) ^ j) e).trans (pow_add _ _ _)
  unfold transportSize
  rw [Nat.add_assoc, pow_add, e']
  field_simp

set_option maxHeartbeats 1200000 in
-- Elaborate the dependent coordinates of the shifted chain at each level.
/-- Apply the exponential product bound to the canonical transformation
on the actual parent chain, starting from any supported level site. -/
theorem retained_gauged_bound_of_chain_data (S : SeqDom) (p : BPt S) (U W : Cfg[S])
    {ε C₂ : ℝ} (hε : 0 ≤ ε) (hC₂ : 0 ≤ C₂) (hSmall : 2 ^ 14 * ε ≤ 1)
    (hSmall' : C₂ * ε ≤ 1 / 2) (hAx : AxialOnBlock S p U)
    (hData : GaugedMoveChainData S p U W ε C₂) {n : ℕ} (hn : n ≤ p.val.1)
    (x : Level[S,n]) (hx : levelPoint S n x ∈ S.Δy p.val) :
    ‖(admissibleTransformation S .mean U W (liftSite[S] n x) : Mat) - 1‖ ≤
      (2 ^ 16 + 4 * C₂) * ε := by
  classical
  let g := admissibleBlockRepresentative S .mean U W p
  let v := fun j => (admissibleFactorData S .mean U W j).2
  let xx := chainSite S n x
  let k := p.val.1 - n
  have hmem : ∀ r ≤ k, levelPoint S (n + r) (xx r) ∈ S.Δy p.val := by
    intro r
    induction r with
    | zero => intro _; exact hx
    | succ r ih =>
      intro hr
      exact parent_mem_determining_block S p (show n + r < p.val.1 by dsimp [k] at hr; omega)
        (xx r) (ih (by omega))
  let H : ℕ → Mat := fun r => (g (n + r) (xx r) * v (n + r) (xx r) : GLN)
  let τ : ℕ → ℝ := fun r => 2 ^ 12 * ((S.L : ℝ) ^ (r + 1) / (S.L : ℝ) ^ k) * ε
  have hTop (l : ℕ) (hl : l = p.val.1) (y : Level[S,l])
      (hy : levelPoint S l y ∈ S.Δy p.val) : g l y * v l y = 1 := by
    subst l
    rw [at_top_eq_centre S p y hy]
    change Axial.rep _ _ _ _ _ _ _ * _ = _
    rw [Axial.rep_of_ge le_rfl]
    exact inv_mul_cancel _
  have hHtop : H k = 1 := by
    change ((g (n + k) (xx k) * v (n + k) (xx k) : GLN) : Mat) = 1
    rw [hTop (n + k) (by dsimp [k]; omega) (xx k) (hmem k le_rfl)]
    exact Units.val_one
  let t : ℕ → GLN := fun r =>
    blockTransport .mean (admissibleFactorData S .mean U W (n + r)).1
      (embedSite[S] (n + r) (parent S (n + r) (xx r))) (hS S) (parentCoordinate S (n + r) (xx r))
  let s : ℕ → GLN := fun r => admissibleStepFactor S .mean U (n + r)
    (admissibleFactorData S .mean U W (n + r)).1 (parent S (n + r) (xx r))
  have hExp (r : ℕ) : ∃ T V : Mat, r < k →
      t r = expU (Complex.I • T) ∧ s r = expU (Complex.I • V) ∧ ‖T‖ ≤ τ r ∧ ‖V‖ ≤ τ r := by
    by_cases hr : r < k
    · have hlt : n + r < p.val.1 := by dsimp [k] at hr; omega
      obtain ⟨T, hT, hT'⟩ := hData.transport (n + r) hlt (xx r) (hmem r hr.le)
      obtain ⟨V, hV, hV'⟩ := hData.step (n + r) hlt (xx r) (hmem r hr.le)
      rw [shifted_transportSize S p ε hn r] at hT' hV'
      exact ⟨T, V, fun _ => ⟨hT, hV, hT', hV'⟩⟩
    · exact ⟨0, 0, fun h => (hr h).elim⟩
  choose T V hExp using hExp
  have hFactors (r : ℕ) : ∃ Z : Mat, (r ≤ k → v (n + r) (xx r) = expU (Complex.I • Z)) ∧
      ‖Z‖ ≤ C₂ * ε := by
    by_cases hr : r ≤ k
    · have hle : n + r ≤ p.val.1 := by dsimp [k] at hr; omega
      obtain ⟨Z, hZ, hZ'⟩ := hData.factor (n + r) hle (xx r) (hmem r hr)
      exact ⟨Z, fun _ => hZ, hZ'⟩
    · exact ⟨0, fun h => (hr h).elim, by simpa using mul_nonneg hC₂ hε⟩
  choose Z hZ hZ' using hFactors
  have hRec (r : ℕ) (hr : r < k) :
      H r = H (r + 1) * exp (-(Complex.I • V r)) * exp (Complex.I • T r) := by
    have hlt : n + r < p.val.1 := by dsimp [k] at hr; omega
    have h := gaugedMove_step S p U W hAx hData hlt (xx r) (hmem r hr.le)
    change g (n + r) (xx r) * v (n + r) (xx r) =
      g (n + (r + 1)) (xx (r + 1)) * v (n + (r + 1)) (xx (r + 1)) * (s r)⁻¹ * t r at h
    rw [(hExp r hr).1, (hExp r hr).2.1, expU_inv] at h
    exact congrArg Units.val h
  have hL : (2 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast (by have := S.three_le_L; omega : 2 ≤ S.L)
  have hBound := CoreLean.gauged_bound (S.L : ℝ) ε C₂ hL hε hC₂ hSmall hSmall'
    k H T V Z hHtop hRec (fun r hr => (hExp r hr).2.2.1) (fun r hr => (hExp r hr).2.2.2)
    hZ' 0 (Nat.zero_le k)
  rw [admissibleTransformation_on_block S .mean U W p hn x hx]
  have he : H 0 * exp (-(Complex.I • Z 0)) = (g n x : Mat) := by
    change ((g n x * v n x * expU (-(Complex.I • Z 0)) : GLN) : Mat) = _
    have hz := hZ 0 (Nat.zero_le k)
    change v n x = _ at hz
    rw [← expU_inv, ← hz, mul_inv_cancel_right]
  rw [he] at hBound
  exact hBound

theorem expMeanLog_of_exponents (S : SeqDom) (T : Pts (hS S) → GLN)
    (Z : Pts (hS S) → Mat) {r : ℝ} (hr : r < Real.log 2)
    (hT : ∀ x, T x = expU (Complex.I • Z x)) (hZ : ∀ x, ‖Z x‖ ≤ r) :
    ∃ V : Mat, expMeanLog S T = expU (Complex.I • V) ∧ ‖V‖ ≤ r := by
  let c : ℂ := ((S.L : ℂ) ^ 4)⁻¹
  have hLog (x : Pts (hS S)) : LogM ((T x : GLN) : Mat) = Complex.I • Z x := by
    rw [hT, expU_val, LogM_exp (by rw [norm_I_smul']; exact (hZ x).trans_lt hr)]
  refine ⟨c • ∑ x, Z x, ?_, ?_⟩
  · unfold expMeanLog
    rw [Finset.sum_congr rfl (fun x _ => hLog x), ← Finset.smul_sum, smul_comm]
  · have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    have hcard : (Fintype.card (Pts (hS S)) : ℝ) = (S.L : ℝ) ^ 4 := by
      rw [card_pts, L_eq]
      push_cast
      rfl
    have hsc : ‖c‖ = ((S.L : ℝ) ^ 4)⁻¹ := by
      dsimp only [c]
      rw [norm_inv, norm_pow, Complex.norm_natCast]
    rw [norm_smul, hsc]
    calc
      _ ≤ ((S.L : ℝ) ^ 4)⁻¹ * ∑ x : Pts (hS S), ‖Z x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((S.L : ℝ) ^ 4)⁻¹ * ∑ _ : Pts (hS S), r :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hZ x)) (by positivity)
      _ = r := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp

private theorem transportSize_eq (S : SeqDom) (p : BPt S) (ε : ℝ) {j : ℕ}
    (hj : j ≤ p.val.1) :
    transportSize S p ε j = 2 ^ 12 * (S.L : ℝ) * ε * ((S.L : ℝ) ^ (p.val.1 - j))⁻¹ := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
  have e : p.val.1 = j + (p.val.1 - j) := by omega
  have e' : (S.L : ℝ) ^ p.val.1 = (S.L : ℝ) ^ j * (S.L : ℝ) ^ (p.val.1 - j) :=
    (congrArg (fun j : ℕ => (S.L : ℝ) ^ j) e).trans (pow_add _ _ _)
  unfold transportSize
  rw [e']
  field_simp
  rw [pow_succ]
  ring

set_option maxHeartbeats 1200000 in
-- Elaborate the coercion from the exponential unit to the matrix norm.
theorem norm_adjoint_of_small_exp (V X : Mat) (hV : ‖V‖ ≤ 1 / 32) :
    ‖Ad (expU (Complex.I • V)) X‖ ≤ (3 / 2 : ℝ) * ‖X‖ := by
  calc
    ‖Ad (expU (Complex.I • V)) X‖ ≤ ‖Ad (expU (Complex.I • V)) X - X‖ + ‖X‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Ad (expU (Complex.I • V)) X - X) X
    _ ≤ 6 * ‖V‖ * ‖X‖ + ‖X‖ := by
      have hBound : ‖Ad (expU (Complex.I • V)) X - X‖ ≤ 6 * ‖V‖ * ‖X‖ :=
        norm_Ad_exp_sub_le hV X
      exact add_le_add hBound le_rfl
    _ ≤ (3 / 2 : ℝ) * ‖X‖ := by
      have h : 6 * ‖V‖ ≤ 1 / 2 := by linarith
      have h' : 6 * ‖V‖ * ‖X‖ + ‖X‖ ≤ (1 / 2 : ℝ) * ‖X‖ + ‖X‖ :=
        add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg X)) le_rfl
      convert h' using 1 <;> ring

/-- The reference and relative-form estimates in the one-step cells
of the determining block. -/
def GaugedMoveLocalLevels (G : GaugeGroup N) (S : SeqDom)
    (p : BPt S) (U W : Cfg[S]) (α ε : ℝ) : Prop :=
  ∀ j < p.val.1, ∀ y : Level[S,j + 1], levelPoint S (j + 1) y ∈ S.Δy p.val →
      let z := embedSite[S] j y
      let D := block z (hS S)
      ∃ (V : Config N (nn (hS S) S.mT S.k j)) (B : Form1 N (nn (hS S) S.mT S.k j)),
        IsGField G V ∧
        (∀ μ ν w, PlaqIn D μ ν w → hs ((plaq V μ ν w : Mat) - 1) ≤ 2 * α) ∧
        (∀ μ w, w ∈ D → w + unit _ μ ∈ D →
          ‖B μ w‖ ≤ 2 * ε * ((S.L : ℝ) ^ (p.val.1 - j))⁻¹ ∧
          V μ w = averaged S U j μ w ∧ moveC V B μ w = (admissibleFactorData S .mean U W j).1 μ w)

/-- The accumulated normalized site factors have a uniformly bounded exponent. -/
def GaugedMoveSiteFactors (S : SeqDom) (p : BPt S) (U W : Cfg[S]) (ε C₂ : ℝ) : Prop :=
  ∀ j ≤ p.val.1, ∀ x : Level[S,j], levelPoint S j x ∈ S.Δy p.val →
    ∃ Z : Mat, (admissibleFactorData S .mean U W j).2 x = expU (Complex.I • Z) ∧
      ‖Z‖ ≤ C₂ * ε

set_option maxHeartbeats 1400000 in
-- Transfer the one-step transport inequalities through equality on the block.
/-- The exact mean-transport exponents and the covariance domain for the
normalized field, for a general real reference configuration. -/
theorem gauged_move_level_transport_estimates (G : GaugeGroup N) (S : SeqDom)
    (p : BPt S) (U W : Cfg[S]) {α ε C₂ : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hSmallP : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α)) ≤ 1 / 131072)
    (hSmallT : 2 ^ 9 * (S.L : ℝ) * (2 * ε) ≤ 1 / 4096)
    (hSmallF : C₂ * ε ≤ 1 / 32)
    (hLocal : GaugedMoveLocalLevels G S p U W α ε)
    (hFactor : GaugedMoveSiteFactors S p U W ε C₂)
    (j : ℕ) (hj : j < p.val.1) (y : Level[S,j + 1])
    (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) :
    let z := embedSite[S] j y
    let F := admissibleFactorData S .mean U W j
    BlockTransportGaugeDomain .mean F.1 F.2 z (hS S) ∧
    (∀ q : Pts (hS S), ‖expsG F.1 z (hS S) q‖ ≤ 1 / 1536) ∧
    ∀ q : Pts (hS S), ∃ T : Mat,
      blockTransport .mean F.1 z (hS S) q * (blockTransport .mean (averaged S U j) z (hS S) q)⁻¹ =
        expU (Complex.I • T) ∧ ‖T‖ ≤ transportSize S p ε j := by
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hSmallDecay (j : ℕ) : ((S.L : ℝ) ^ (p.val.1 - j))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  intro z F
  have hjk := hj.trans_le p.property.1
  have hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S hjk)
  obtain ⟨V, B, hV, hP, hB⟩ := hLocal j hj y hy
  let b := 2 * ε * ((S.L : ℝ) ^ (p.val.1 - j))⁻¹
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hb' : b ≤ 2 * ε := by
    exact mul_le_of_le_one_right (by positivity) (hSmallDecay j)
  have hP' : PlaqBound V (block z (hS S)) (Real.sqrt N * (2 * α)) := by
    intro μ ν w _ hp
    exact (opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left (hP _ _ _ hp) (Real.sqrt_nonneg _))
  have hCast : ((2 * hS S + 1 : ℕ) : ℝ) = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
  have hSmallε : 2 ^ 9 * ((2 * hS S + 1 : ℕ) : ℝ) * b ≤ 1 / 4096 := by
    rw [hCast]
    exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans hSmallT
  have hNorm : ∀ μ w, w ∈ block z (hS S) → w + unit _ μ ∈ block z (hS S) → ‖B μ w‖ ≤ b :=
    fun μ w hw hw' => (hB μ w hw hw').1
  have hbmem (w : Level[S,j]) (hw : Bm z (hS S) w) : w ∈ block z (hS S) :=
    ⟨_, hw, (StraightExtension.ofs_rep _ _ _).symm⟩
  have hRef (μ : Fin 4) (w : Level[S,j]) (hw : Bm z (hS S) w)
      (hw' : Bm z (hS S) (w + unit _ μ)) : V μ w = averaged S U j μ w :=
    (hB μ w (hbmem _ hw) (hbmem _ hw')).2.1
  have hMov (μ : Fin 4) (w : Level[S,j]) (hw : Bm z (hS S) w)
      (hw' : Bm z (hS S) (w + unit _ μ)) : moveC V B μ w = F.1 μ w :=
    (hB μ w (hbmem _ hw) (hbmem _ hw')).2.2
  have hMove (q : Pts (hS S)) := retained_moved_mean_transport_with_slack
    G V hV z (hS S) hSize B (by positivity) hb hSmallP hSmallε hP' hNorm q
  simp only [trans_local hSize hRef, trans_local hSize hMov, expsG_local hSize hMov] at hMove
  have hz : levelPoint S j z ∈ S.Δy p.val := by
    rw [levelPoint_up S hjk]
    exact hy
  obtain ⟨Z, hZ, hZn⟩ := hFactor j hj.le z hz
  refine ⟨⟨fun X => ?_, fun q i => ?_⟩, fun q => (hMove q).2.2, fun q => ?_⟩
  · rw [hZ]
    exact (norm_adjoint_of_small_exp Z X (hZn.trans hSmallF)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg X))
  · exact (norm_le_pi_norm _ i).trans ((hMove q).2.2.trans (by norm_num))
  · obtain ⟨T, hT, hTn⟩ := (hMove q).1
    refine ⟨T, hT, hTn.trans ?_⟩
    rw [hCast, transportSize_eq S p ε hj.le]
    dsimp only [b]
    have hp : 0 ≤ (S.L : ℝ) * ε * ((S.L : ℝ) ^ (p.val.1 - j))⁻¹ := by positivity
    nlinarith

/-- Local real-background and relative-form estimates give the three
one-step inputs of the gauged-move product. -/
theorem gaugedMoveChainData_of_local_levels (G : GaugeGroup N) (S : SeqDom)
    (p : BPt S) (U W : Cfg[S]) {α ε C₂ : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hSmallP : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α)) ≤ 1 / 131072)
    (hSmallT : 2 ^ 9 * (S.L : ℝ) * (2 * ε) ≤ 1 / 4096)
    (hSmallLog : 2 ^ 12 * (S.L : ℝ) * ε < Real.log 2)
    (hSmallF : C₂ * ε ≤ 1 / 32)
    (hAx : AxialOnBlock S p U) (hLocal : GaugedMoveLocalLevels G S p U W α ε)
    (hFactor : GaugedMoveSiteFactors S p U W ε C₂) : GaugedMoveChainData S p U W ε C₂ := by
  have hConclusions :=
    gauged_move_level_transport_estimates G S p U W hα hε hSmallP hSmallT hSmallF hLocal hFactor
  refine ⟨?_, ?_, ?_, hFactor⟩
  · intro j hj x hx
    exact (hConclusions j hj (parent S j x) (parent_mem_determining_block S p hj x hx)).1
  · intro j hj x hx
    have he := (hConclusions j hj (parent S j x) (parent_mem_determining_block S p hj x hx)).2.2
      (parentCoordinate S j x)
    change (∃ T : Mat,
      blockTransport .mean (admissibleFactorData S .mean U W j).1
        (embedSite[S] j (parent S j x)) (hS S) (parentCoordinate S j x) *
      (transportFromParent S .mean U j x)⁻¹ = expU (Complex.I • T) ∧
      ‖T‖ ≤ transportSize S p ε j) at he
    simpa only [hAx j hj x hx, _root_.inv_one, mul_one] using he
  · intro j hj x hx
    let F := admissibleFactorData S .mean U W j
    let z := embedSite[S] j (parent S j x)
    choose Z hZ hZn using
      (hConclusions j hj (parent S j x) (parent_mem_determining_block S p hj x hx)).2.2
    refine expMeanLog_of_exponents S _ Z ?_ hZ hZn
    rw [transportSize_eq S p ε hj.le]
    have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
    exact (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL))).trans_lt hSmallLog

end

end CoreLean.RetainedGaugedBound
