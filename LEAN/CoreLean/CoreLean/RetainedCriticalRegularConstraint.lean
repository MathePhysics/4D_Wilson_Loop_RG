module

public import CoreLean.RetainedCriticalRegularLocalEstimate
public import CoreLean.RetainedLandauBoxAverages
public import CoreLean.RetainedLandauConstraintDataBound

@[expose] public section

/-! The local data read by the constraint at an observation row. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  MultiscaleAverages AxialReference RelativeAverage LatticePaths RetainedInteriorStraddling BlockPaths
  BlockFormDirichlet.LayerBump SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- A constraint row reads its own value and the bonds in the
preceding-level blocks of its exterior endpoints. -/
def criticalRegularConstraintUses (S : SeqDom) (c b : LBond S) : Prop :=
  b = c ∨ ∃ n : ℕ, c.scale = n + 1 ∧ b.scale = n ∧
    ∃ p : Torus[S], (p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) ∧
      p ∉ S.Ω (n + 1) ∧
      let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
      Bm z (hS S) (crd S n b.val.2.1) ∧
        Bm z (hS S) (crd S n b.val.2.1 + unit _ b.val.2.2)

/-- The actual constraint input rows lie within two row spacings
of the initial endpoint of the constraint. -/
theorem critical_regular_constraint_use_distance (S : SeqDom) (c b : LBond S)
    (hRead : criticalRegularConstraintUses S c b) :
    dist b.val.2.1 c.val.2.1 ≤ 2 * sp S.L S.k c.scale ∧
      dist (S.bend b.scale b.val.2.1 b.val.2.2) c.val.2.1 ≤ 2 * sp S.L S.k c.scale := by
  have ha := Lattices.sp_pos (k := S.k) S.Lpos c.scale
  rcases hRead with rfl | ⟨n, hc, hb, p, hp, _hpOut, hBoxes⟩
  · refine ⟨?_, ?_⟩
    · rw [dist_self]
      exact mul_nonneg (by norm_num) ha.le
    · rw [dist_comm]
      exact (S.dist_bend _ _ _).trans (le_mul_of_one_le_left ha.le (by norm_num))
  let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
  obtain ⟨h₀, h₁⟩ := hBoxes
  have hcK : c.scale ≤ S.k := c.property.1
  have hn : n < S.k := by omega
  have hcLat : c.val.2.1 ∈ S.TL c.scale := c.property.2.1
  have hpTL : p ∈ S.TL (n + 1) := by
    rcases hp with rfl | rfl
    · simpa only [← hc] using hcLat
    · simpa only [← hc] using S.bend_mem hcLat c.val.2.2
  have hpNear : dist p c.val.2.1 ≤ sp S.L S.k c.scale := by
    rcases hp with rfl | rfl
    · rw [dist_self]
      exact ha.le
    · rw [dist_comm]
      exact S.dist_bend _ _ _
  have hLocal (x : Site (nn (hS S) S.mT S.k n)) (hx : Bm z (hS S) x) :
      dist (levelPoint S n x) p ≤ sp S.L S.k (n + 1) / 2 := by
    let y := crd S (n + 1) p
    let d := rep z (hS S) x
    have hCell := child_mem_parent_cell S hn y d hx
    change levelPoint S n (ofs z d) ∈ Δ S.L S.k S.mT (n + 1) (levelPoint S (n + 1) y) at hCell
    have hy : levelPoint S (n + 1) y = p := levelPoint_crd S hn.succ_le hpTL
    rw [StraightExtension.ofs_rep z (hS S) x, hy] at hCell
    simpa only [Δ, mem_cell, dist_eq_norm] using hCell
  have hStart : levelPoint S n (crd S n b.val.2.1) = b.val.2.1 := by
    apply levelPoint_crd S hn.le
    have hp : b.val.2.1 ∈ S.TL b.scale := b.property.2.1
    rwa [hb] at hp
  have hEnd : levelPoint S n (crd S n b.val.2.1 + unit _ b.val.2.2) =
      S.bend b.scale b.val.2.1 b.val.2.2 := by
    rw [levelPoint_step S hn.le, hStart, hb, SFBounds.bend_eq_step]
  refine ⟨?_, ?_⟩
  · have h := hLocal _ h₀
    rw [hStart] at h
    exact (dist_triangle _ p _).trans (by rw [← hc] at h; linarith only [h, hpNear, ha])
  · have h := hLocal _ h₁
    rw [hEnd] at h
    exact (dist_triangle _ p _).trans (by rw [← hc] at h; linarith only [h, hpNear, ha])

/-- The inner rows are selected by the distance from their first
endpoint. Outside that ball the determining-centre weight decays
at least as fast as the manuscript requires. -/
theorem critical_regular_constraint_row_distance (S : SeqDom) {t : ℕ}
    (hEmpty : ∀ n, t < n → S.Ω n = ∅) (z : Site (SequenceAverages.N0 S))
    (r : ℝ) (c : LBond S) :
    let near := dist c.val.2.1 (S.ef z) ≤ r * sp S.L S.k t
    (¬ near → r - 2 ≤ S.dF (layerInitialCenter c).val z) ∧
    (near → ∀ b, criticalRegularConstraintUses S c b →
      dist b.val.2.1 (S.ef z) ≤ (r + 2) * sp S.L S.k t ∧
      dist (S.bend b.scale b.val.2.1 b.val.2.2) (S.ef z) ≤ (r + 2) * sp S.L S.k t) := by
  intro near
  have ht : c.scale ≤ t := by
    by_contra! h
    have hMem : c.val.2.1 ∈ S.Ω c.scale ∨
        c.val.2.1 + step S c.scale c.val.2.2 ∈ S.Ω c.scale := c.property.2.2.1
    rw [hEmpty _ h] at hMem
    exact hMem.elim id id
  constructor
  · intro hFar
    have hFar' : r * sp S.L S.k t < dist (S.ef (initialFine S c)) (S.ef z) := by
      rw [ef_initialFine]
      exact lt_of_not_ge hFar
    rw [dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)] at hFar'
    have ha := a0_pos S
    have hLower : r ≤ (Blocks.dinf (initialFine S c) z : ℝ) / (S.L : ℝ)^t := by
      apply (le_div_iff₀ (pow_pos (by exact_mod_cast S.Lpos : (0 : ℝ) < S.L) t)).mpr
      apply le_of_mul_le_mul_right _ ha
      exact (le_of_eq (by change (_ : ℝ) = r * ((S.L : ℝ)^t * a0 S); ring)).trans hFar'.le
    have hDist := S.dF_ge_dinf (hEmpty (t + 1) (by omega)) (initialFine S c) z
    have hNear := dF_bc_le S (initialFine S c)
    have hTri := S.dF_triangle (initialFine S c) (layerInitialCenter c).val z
    have hEq : S.dF (initialFine S c) (layerInitialCenter c).val ≤ 2 := hNear
    linarith only [hLower, hDist, hTri, hEq]
  · intro hNear b hb
    have hUse := critical_regular_constraint_use_distance S c b hb
    have hStep : 2 * sp S.L S.k c.scale ≤ 2 * sp S.L S.k t :=
      mul_le_mul_of_nonneg_left (S.sp_mono ht) (by norm_num)
    have hBound (p : Torus[S]) (hp : dist p c.val.2.1 ≤ 2 * sp S.L S.k c.scale) :
        dist p (S.ef z) ≤ (r + 2) * sp S.L S.k t := by
      exact (dist_triangle p _ _).trans ((add_le_add (hp.trans hStep) hNear).trans_eq (by ring))
    exact ⟨hBound _ hUse.1, hBound _ hUse.2⟩

/-- An exterior mean reads only the datum rows in its endpoint block. -/
theorem critical_regular_constraint_local_transport (S : SeqDom)
    (V V' : LBond S → Matˣ) (c : LBond S)
    (hData : ∀ b, criticalRegularConstraintUses S c b → V b = V' b)
    (n : ℕ) (hc : c.scale = n + 1) (p : Torus[S])
    (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2)
    (hpIn : p ∉ S.Ω (n + 1)) (x : Pts (hS S)) :
    let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
    trans (layerConfig S V n) z (hS S) x = trans (layerConfig S V' n) z (hS S) x := by
  classical
  intro z
  have hn : n < S.k := by
    have h := c.property.1
    change c.scale ≤ S.k at h
    rw [hc] at h
    exact h
  have hSize := RetainedInteriorAveragesStep.level_size S hn
  have hLocal (i : Fin 4) (x : Site (nn (hS S) S.mT S.k n))
      (hx : Bm z (hS S) x) (hx' : Bm z (hS S) (x + unit _ i)) :
      layerConfig S V n i x = layerConfig S V' n i x := by
    unfold layerConfig
    dsimp only
    split
    · rename_i hRow
      apply hData
      refine Or.inr ⟨n, hc, rfl, p, hp, hpIn, ?_⟩
      change Bm z (hS S) (crd S n (levelPoint S n x)) ∧
        Bm z (hS S) (crd S n (levelPoint S n x) + unit _ i)
      rw [levelCoordinates S hn.le]
      exact ⟨hx, hx'⟩
    · rfl
  exact RelativeAverage.trans_local (by omega : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n)
    (y := z) hLocal x
/-- Agreement on the rows read by a constraint suffices for equality
of its actual logarithmic value. -/
theorem critical_regular_constraint_local (S : SeqDom)
    (V V' V₀ : LBond S → Matˣ) (c : LBond S)
    (hData : ∀ b, criticalRegularConstraintUses S c b → V b = V' b) :
    constraintField S .mean V V₀ c = constraintField S .mean V' V₀ c := by
  classical
  have hOwn : V c = V' c := hData c (Or.inl rfl)
  have hFactor (p : Torus[S]) (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
      constraintFactor S .mean V V₀ c.scale p = constraintFactor S .mean V' V₀ c.scale p := by
    cases hc : c.scale with
    | zero => rfl
    | succ n =>
      by_cases hpIn : p ∈ S.Ω (n + 1)
      · simp only [constraintFactor, ite_eq_left hpIn]
      let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
      have hEq :
          (fun x : Pts (hS S) => trans (layerConfig S V n) z (hS S) x *
            (trans (layerConfig S V₀ n) z (hS S) x)⁻¹) =
          fun x : Pts (hS S) => trans (layerConfig S V' n) z (hS S) x *
            (trans (layerConfig S V₀ n) z (hS S) x)⁻¹ := by
        funext x
        have hh := critical_regular_constraint_local_transport S V V' c hData n hc p hp hpIn x
        dsimp only at hh
        rw [hh]
      simpa only [constraintFactor, ite_eq_right hpIn, blockTransport, z] using congrArg (expMeanLog S) hEq
  unfold constraintField
  rw [hFactor _ (Or.inl rfl), hFactor _ (Or.inr rfl), hOwn]

/-- At the trivial field the principal constraint has the local
data bound, obtained by applying the checked global bound to the
prescribed rows and inserting identities elsewhere. -/
theorem critical_regular_trivial_constraint_bound [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cRep : ℝ, 0 < cRep ∧
    ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (V : LBond S → Matˣ), (∀ b, V b ∈ G.carrier) →
      ∀ (c : LBond S) (ε : ℝ), 0 ≤ ε → ε ≤ cRep →
        (∀ b, criticalRegularConstraintUses S c b → ‖(V b : Mat) - 1‖ ≤ ε) →
        c.ac * ‖constraintField S .mean V (layerData S oneC) c‖ ≤ 480 * (S.L : ℝ) * ε := by
  obtain ⟨cRep, rG, hc, _, _, hBound⟩ := retained_layerConstraintData_bound G hGc h hh
  refine ⟨cRep, hc, ?_⟩
  intro S hS hSize hRM V hV c ε hε hSmall hVSmall
  classical
  let W (b : LBond S) : Matˣ := if criticalRegularConstraintUses S c b then V b else 1
  have hW (b : LBond S) : W b ∈ G.carrier := by
    unfold W
    split_ifs
    · exact hV b
    · exact G.carrier.one_mem
  have hVW (b : LBond S) (hb : criticalRegularConstraintUses S c b) : V b = W b :=
    (ite_eq_left hb).symm
  let U₀ : Config N (SequenceAverages.N0 S) := oneC
  have hOne (b : LBond S) : layerData S U₀ b = 1 := by
    unfold layerData U₀
    rw [averaged_oneC]
    rfl
  have hClose (b : LBond S) : ‖((W b * (layerData S U₀ b)⁻¹ : Matˣ) : Mat) - 1‖ ≤ ε := by
    rw [hOne, _root_.inv_one, mul_one]
    unfold W
    split_ifs with hb
    · exact hVSmall b hb
    · simpa only [Units.val_one, sub_self, norm_zero] using hε
  have hU₀ : LatticeKappa.IsGField G U₀ := fun _ _ => G.carrier.one_mem
  have hP₀ : ∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ 0 * (a0 S / sp S.L S.k j)^2 := by
    intro j hj i k x hik hx
    simp [U₀, oneC, plaq_eq, CoreLean.SupportCont.hs_zero]
  have h := hBound S hS hSize hRM U₀ W 0 ε le_rfl hc.le hε hSmall hU₀ hP₀ hW hClose c
  have hEq := critical_regular_constraint_local S V W (layerData S U₀) c hVW
  rw [hEq, ← h.2.2.1]
  have hNorm := h.2.1
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le] at hNorm

end

end CoreLean.RetainedVariational
