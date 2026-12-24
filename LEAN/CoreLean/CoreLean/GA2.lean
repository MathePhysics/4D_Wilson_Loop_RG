module

public import CoreLean.GA1
public import CoreLean.GQ3
public import CoreLean.WalkProjInstG
public import CoreLean.GWC1

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒜_□` at a configuration with the frame data

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): "By the local block bounds …:
`𝒜_□ ≔ χDG'_□Q'^*χ`, `(2B_sf, 1, δ)`". In the operators of `gwTerms` the left factor is `D`, without `χ`, and the term is
taken one direction at a time: `𝒜_{□,κ} = D_κπG_qQ'^*χ` with `G_q = a₀²G'_□`. On single data `Zδ_{y'}` at a point `y'` of
`□`, `g = Q'^*χ(Zδ_{y'})` is supported in `Δ(y')` and bounded by `2‖Z‖` (the inverse transports at most double the norms),
`D_κ` commutes with `π` for links in `G^c` (`Dd_comm_pi`), `‖π X‖ ≤ √N‖X‖`, and `local_grad` bounds `D_κG'_□g` at every
site. A site `x` of the block of a point `y ∈ □̃⁶` has local layer at most `j + 1 ≤ j(y) + 2` (`cubeT_sc_le`,
`sc_ge_of_near`) and is within the weighted distance `2` of `y` and of its local block centre (`dF_bc_le`, `dF_bcT_le`).
The values vanish off the neighbourhood of the Dirichlet domain of the cube, which lies in `□̃⁵`, whose block centres lie
in `□̃⁶` (`nearD_cubeDir_mem`, `bc_mem_enl6_of_enl5`).
* `Qsd_congr_detB`, `Dfw_Gp'_off`, `gwA`, `gwA_val`, `gwA_single_sum`, `gwA_single`, `gwAConst`, `gwA_HB_frame`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `Q'^*` reads its argument at the points of `𝐁` only. -/
lemma Qsd_congr_detB {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) {g g' : Site (SequenceAverages.N0 S) → Mat}
    (h : ∀ z ∈ detB S.toDomSeq, g z = g' z) : Qsd S U g = Qsd S U g' := by
  funext x
  rw [Qsd_val, Qsd_val, h _ (bc_mem_detB S x)]

/-- **`D_κG'` vanishes off the neighbourhood of the Dirichlet domain.** -/
lemma Dfw_Gp'_off (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) (W : Site (SequenceAverages.N0 T) →
    Site (SequenceAverages.N0 T) → GLN) (D : Set (Site (SequenceAverages.N0 T))) (κ : Fin 4)
    (g : Site (SequenceAverages.N0 T) → Mat) {x : Site (SequenceAverages.N0 T)} (hx : x ∉ nearD T D) :
    Dfw 1 U κ (Gp' T.toDomSeq U W D g) x = 0 := by
  have hx0 : x ∉ D := fun h => hx (mem_nearD_of_mem h)
  have hx1 : x + unit _ κ ∉ D := fun h =>
    hx ⟨_, h, by
      have h1 := SFBounds.dinf_add_unit' T x κ
      first
        | exact h1
        | exact (Blocks.dinf_comm _ _).trans_le h1⟩
  have e0 := Gp'_out T.toDomSeq U W D g hx0
  have e1 := Gp'_out T.toDomSeq U W D g hx1
  simp only [Dfw, _root_.inv_one, one_smul]
  rw [e0, e1, sub_zero]
  simp [Ad]

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)

/-- **`𝒜_{□,κ} = D_κπG_qQ'^*χ`**, from data to sources. -/
def gwA {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : Op :=
  DdL true U κ * ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U) * Qsd S U *
    hmulL (inC hM hR (q := q))

/-- **The value of `𝒜_{□,κ}`** for links in `G^c`. -/
lemma gwA_val {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, U μ x ∈ G.complexified) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (f : Fine → Mat) (x : Fine) :
    gwA hme heM hD hG κ U hq f x = a2 • piProj hG (Dfw 1 U κ
      (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Qsd S U (hmulL (inC hM hR (q := q)) f))) x) := by
  set w := Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Qsd S U (hmulL (inC hM hR (q := q)) f)) with hw
  have e1 : ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U)
      (Qsd S U (hmulL (inC hM hR (q := q)) f)) = a2 • piF0 hG Set.univ w := by
    simp only [Module.End.mul_apply, Gqaop, LinearMap.smul_apply, map_smul]
    rfl
  have e2 : gwA hme heM hD hG κ U hq f = DdL true U κ (a2 • piF0 hG Set.univ w) := by
    show DdL true U κ (((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U)
      (Qsd S U (hmulL (inC hM hR (q := q)) f))) = _
    rw [e1]
  have e4 : DdL true U κ (a2 • piF0 hG Set.univ w) = a2 • piF0 hG Set.univ (Dfw 1 U κ w) :=
    (Dd_smul' true U κ _ _).trans (congrArg _ (Dd_comm_pi hG U hUc true κ _))
  rw [e2, e4]
  show a2 • (piF0 hG Set.univ (Dfw 1 U κ w)) x = _
  congr 1
  simp [piF0]

/-- **`𝒜_{□,κ}ν = Σ_{y'}𝒜_{□,κ}(ν(y')δ_{y'})`.** -/
lemma gwA_single_sum {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (f : Fine → Mat) :
    gwA hme heM hD hG κ U hq f = ∑ y' : Bp S, gwA hme heM hD hG κ U hq (Pi.single y'.1 (f y'.1)) := by
  classical
  have hQ : Qsd S U (hmulL (inC hM hR (q := q)) f) =
      Qsd S U (hmulL (inC hM hR (q := q)) (∑ y' : Bp S, Pi.single y'.1 (f y'.1))) := by
    refine Qsd_congr_detB U fun z hz => ?_
    change ((inC hM hR (q := q) z : ℝ) : ℂ) • f z =
      ((inC hM hR (q := q) z : ℝ) : ℂ) • (∑ y' : Bp S, Pi.single y'.1 (f y'.1) : Fine → Mat) z
    have hs : (∑ y' : Bp S, Pi.single y'.1 (f y'.1) : Fine → Mat) z = f z := by
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨z, hz⟩]
      · simp
      · intro y' _ hne
        have : z ≠ y'.1 := fun h => hne (Subtype.ext h.symm)
        simp [Pi.single_eq_of_ne this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs]
  have h : gwA hme heM hD hG κ U hq f = gwA hme heM hD hG κ U hq (∑ y' : Bp S, Pi.single y'.1 (f y'.1)) := by
    show (DdL true U κ * ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U))
        (Qsd S U (hmulL (inC hM hR (q := q)) f)) =
      (DdL true U κ * ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U))
        (Qsd S U (hmulL (inC hM hR (q := q)) (∑ y' : Bp S, Pi.single y'.1 (f y'.1))))
    rw [hQ]
  rw [h, map_sum]

open scoped Classical in
/-- **`𝒜_{□,κ}` on single data** at a configuration with the frame data of the local sequence: at every site `x`,
`‖𝒜_{□,κ}(Zδ_{y'})(x)‖ ≤ a₀²√N·K_g L^{j^□(x)}e^{-(7/8)δd(y^□(x), y')}·2‖Z‖`. -/
theorem gwA_single {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (V : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, V μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (B : Fin 4 → Fine → Mat) (u : Fine → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B) α₁
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))) η
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ)
    (hGp : Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =
      SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)))
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) *
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) →
      V μ z = (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)).gauge u μ z)
    (y' : Bp S) (Z : Mat) (x : Fine) :
    ‖gwA hme heM hD hG κ V hq (Pi.single y'.1 Z) x‖ ≤
      SequenceAverages.a0 S ^ 2 * Real.sqrt N *
        (Real.sqrt N * Cg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) α₁ *
        (S.L : ℝ) ^ ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc x) *
        Real.exp (-(7 / 8 * δ * S.dF (bc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq x) y'.1)) *
        (2 * ‖Z‖)) := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  set g : Fine → Mat := Qsd S V (hmulL (inC hM hR (q := q)) (Pi.single y'.1 Z)) with hgd
  set X := Dfw 1 V κ (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g) x
    with hXd
  set R := Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
    (S.L : ℝ) ^ (T.toDomSeq.sc x) * Real.exp (-(7 / 8 * δ * S.dF (bc T.toDomSeq x) y'.1)) * (2 * ‖Z‖) with hRd
  have hR0 : 0 ≤ R := by
    have := hcn.2
    simp only [hRd]; positivity
  have hval : ‖gwA hme heM hD hG κ V hq (Pi.single y'.1 Z) x‖ ≤ SequenceAverages.a0 S ^ 2 * Real.sqrt N * ‖X‖ := by
    rw [gwA_val hme heM hD hG κ V hUc hq, norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) (sq_nonneg _)
  refine hval.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  by_cases h0 : inC hM hR (q := q) y'.1 = 0
  · -- `χ` kills the datum
    have hg0 : g = 0 := by
      funext x'
      rw [hgd, Qsd_val]
      change Ad _ (((inC hM hR (q := q) (bc S.toDomSeq x') : ℝ) : ℂ) • (Pi.single y'.1 Z : Fine → Mat)
        (bc S.toDomSeq x')) = 0
      by_cases hb : bc S.toDomSeq x' = y'.1
      · rw [hb, h0]; simp [Ad]
      · rw [Pi.single_eq_of_ne hb]; simp [Ad]
    have hG0 : Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) g = 0 := by
      rw [hg0]; exact map_zero _
    have hX0 : X = 0 := by
      rw [hXd, hG0]
      change Dfw 1 V κ (fun _ : Fine => (0 : Mat)) x = 0
      simp [Dfw, Ad]
    rw [hX0, norm_zero]
    exact hR0
  · -- the datum lies in `□`
    have hy'c : dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by
      have := inC_ne hM hR h0
      have := sM_pos (S := S) q.1
      linarith
    have hgsupp : ∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x' = 0 := by
      intro x' hx'
      rw [hgd, Qsd_val]
      have hb : bc S.toDomSeq x' ≠ y'.1 := by
        intro hb
        apply hx'
        have := mem_blk_bc (S := S) x'
        rw [hb] at this
        exact this
      change Ad _ (((inC hM hR (q := q) (bc S.toDomSeq x') : ℝ) : ℂ) • (Pi.single y'.1 Z : Fine → Mat)
        (bc S.toDomSeq x')) = 0
      rw [Pi.single_eq_of_ne hb]; simp [Ad]
    have hgb : ∀ x', ‖g x'‖ ≤ 2 * ‖Z‖ := by
      intro x'
      rw [hgd, Qsd_val]
      refine (hWS _ (bc_mem_detB S x') x' _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      change ‖((inC hM hR (q := q) (bc S.toDomSeq x') : ℝ) : ℂ) • (Pi.single y'.1 Z : Fine → Mat)
        (bc S.toDomSeq x')‖ ≤ ‖Z‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := inC_abs hM hR (q := q) (bc S.toDomSeq x')
      have h2 : ‖(Pi.single y'.1 Z : Fine → Mat) (bc S.toDomSeq x')‖ ≤ ‖Z‖ := by
        by_cases hb : bc S.toDomSeq x' = y'.1
        · rw [hb, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hb, norm_zero]; exact norm_nonneg _
      calc |inC hM hR (q := q) (bc S.toDomSeq x')| * ‖(Pi.single y'.1 Z : Fine → Mat) (bc S.toDomSeq x')‖
          ≤ 1 * ‖Z‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = ‖Z‖ := one_mul _
    exact local_grad hM hR (inD_of_inDdir S hM hR hD hq) hme heM V B u hu H hGp hbond κ g y'.2 hy'c
      (by positivity) hgsupp hgb x

/-- **The constant of the block bound of `𝒜_{□,κ}`**: `2a₀√N K_g L² e^{4ρ}`, `K_g = √N C_g`, `ρ = (7/8)δ`. -/
def gwAConst (S : SeqDom) (Kg δ : ℝ) : ℝ :=
  2 * SequenceAverages.a0 S * Real.sqrt N * Kg * (S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * δ))

end WalkFamilies
end CoreLean

end
