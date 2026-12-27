module

public import CoreLean.SequenceSymmetry
public import CoreLean.RelativeAverageRef
public import CoreLean.WilsonLoop.Core.CompressedInverseCoercive
public import CoreLean.WilsonLoop.Core.DifferencesOneMap
public import CoreLean.WilsonLoop.Core.LevelOperatorsNearOne
public import CoreLean.WilsonLoop.Core.WeightedPairingStar
public import CoreLean.WilsonLoop.Proof.BlockAverage

/-!
# The operators of a sequence at the trivial configuration

At the trivial configuration `𝐔 = 1` every loop of every average is `1`, so that for a logarithm
with `log 1 = 0` the iterated averages are trivial, `M^j(1) = 1`, whatever the domain of the
logarithm (`MultiscaleAverages.Mpow_one`).  The operators of a sequence (Core `def:operators`)
are then real: the block averages `Q'(1)` are plain means over the blocks, and the differences
`D_1` have real coefficients.  So they commute with the pointwise conjugate transpose `λ ↦ λ^*`,
and the compressions onto `𝔤^c` do too (`proj_conjTranspose`).  The means reproduce the constants,
which are the kernel of `D_1` on the torus (`periodic_of_D0_one_eq_zero`).

With the positivity of the trace pairings on `(f^*, f)` (`WeightedPairingStar`), this gives
`⟨λ^*, Δ'_𝖺(1)λ⟩ = ⟨(D_1λ)^*, D_1λ⟩ + Σ_{y ∈ 𝐁}𝖺_{j(y)}a_y²tr((Q'λ)(y)^*(Q'λ)(y))`
(`pairForm0_star_DeltaP_one`), which vanishes only for `λ = 0`, the determining set `𝐁` being
nonempty (`SeqDom.detSet_nonempty`).

## Main statements

* `CoreLean.SeqDom.detSet_nonempty`: the determining set of a sequence is nonempty.
* `CoreLean.MultiscaleAverages.Mpow_one`: `M^j(1) = 1` for a logarithm with `log 1 = 0`.
* `CoreLean.SequenceOperators.Qpseq_one_map`, `Qpseq_one_star`, `Qpseq_one_const`: `Q'(1)`
  commutes with the pointwise real-linear maps, among them the conjugate transpose, and
  reproduces the constants.
* `CoreLean.SequenceOperators.D0L_one_map`, `Ds1L_one_map`, `D0L_one_const`: `D_1` and `D_1^*`
  commute with the pointwise real-linear maps, and `D_1` kills the constants.
* `CoreLean.SequenceOperators.D0L_one_star`, `piF0_star`, `piF1_star`: so do `D_1` and the
  compressions `π`.
* `CoreLean.SequenceOperators.pairForm0_star_DeltaP_one`: the form of `Δ'_𝖺(1)` on `(λ^*, λ)`.
* `CoreLean.SequenceOperators.eq_zero_of_pairForm0_star_DeltaP_one`: it is definite.

## References

* Core `def:operators`, `thm:landau-operators`(i); Supplement `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices SequenceIndex

/-! ### The determining set is nonempty -/

namespace Lattices.SeqDom

variable (S : SeqDom)

/-- **A nonempty domain `Ω_j` of a sequence contains a point of its lattice `T^{(j)}`**: `Ω_0` is
the torus, and for `1 ≤ j ≤ k` the domain `Ω_j` is a union of cells centred at points of a
sublattice of `T^{(j)}`, each containing its centre. -/
theorem exists_mem_Ω_inter_TL {j : ℕ} (hj : j ≤ S.k) (h : (S.Ω j).Nonempty) :
    (S.Ω j ∩ S.TL j).Nonempty := by
  rcases Nat.eq_zero_or_pos j with rfl | hj₁
  · refine ⟨0, by rw [S.Ω_zero]; exact Set.mem_univ _, fun ν ↦ ⟨0, by simp⟩⟩
  obtain ⟨C, hC, hΩ⟩ := S.cubes j hj₁ hj
  obtain ⟨x, hx⟩ := h
  rw [hΩ] at hx ⊢
  obtain ⟨c, hc, -⟩ := Set.mem_iUnion₂.1 hx
  refine ⟨c, Set.mem_iUnion₂.2 ⟨c, hc, Metric.mem_closedBall_self ?_⟩, lat_subset rfl (hC hc)⟩
  have := sp_pos (k := S.k) (by have := S.three_le_L; omega : 0 < S.L) j
  positivity

/-- **The determining set `𝐁` of a sequence is nonempty**: `Ω_0` is the torus and `Ω_{k+1} = ∅`,
so the last nonempty domain `Ω_j` is followed by an empty one, and the points of `Ω_j ∩ T^{(j)}`
lie in the layer `Γ_j` (`exists_mem_Ω_inter_TL`). -/
theorem detSet_nonempty : S.detSet.Nonempty := by
  classical
  have hex : ∃ j, ¬ (S.Ω j).Nonempty :=
    ⟨S.k + 1, by rw [S.Ω_top _ (Nat.lt_succ_self _)]; exact Set.not_nonempty_empty⟩
  have h0 : (S.Ω 0).Nonempty := by rw [S.Ω_zero]; exact Set.univ_nonempty
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h ↦ (h ▸ Nat.find_spec hex) h0
  have hne : (S.Ω j).Nonempty := not_not.1 (Nat.find_min hex (by omega))
  have hempty : S.Ω (j + 1) = ∅ := Set.not_nonempty_iff_eq_empty.1 (hj ▸ Nat.find_spec hex)
  have hjk : j ≤ S.k := by
    by_contra h
    rw [S.Ω_top j (by omega)] at hne
    exact Set.not_nonempty_empty hne
  obtain ⟨y, hy⟩ := S.exists_mem_Ω_inter_TL hjk hne
  exact ⟨(j, y), hjk, hy, by rw [hempty]; exact Set.notMem_empty y⟩

end Lattices.SeqDom

instance (S : SeqDom) : Nonempty (BPt S) := S.detSet_nonempty.to_subtype

/-! ### The averages of the trivial configuration -/

namespace MultiscaleAverages

variable {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The average of the trivial configuration is trivial** for a logarithm with `log 1 = 0`,
whatever its domain: the loops are `1` (`Average.avg_of_forall_loop_eq_one`). -/
theorem Mcfg_one (hlog : log 1 = 0) (j : ℕ) : Mcfg h m k inN log j 1 = 1 := by
  funext κ y
  unfold Mcfg AverageHolo.avgG AverageHolo.avgZ
  simp only [Config.hol_one, Pi.one_apply]
  exact Average.avg_of_forall_loop_eq_one hlog (by simp [Average.loop])

/-- **The iterated averages of the trivial configuration are trivial**, `M^j(1) = 1`, for a
logarithm with `log 1 = 0` (`Mcfg_one`).  It contains upstream's `LevelsBridge.mpow_oneC`, the case
of the holomorphic averages (`log = LogM`), and `MultiscaleAverages.Mpow_inBall_one`, the case of
the group mean on a ball, without its bound `j ≤ k`. -/
theorem Mpow_one (hlog : log 1 = 0) : ∀ j, Mpow h m k inN log 1 j = 1
  | 0 => rfl
  | j + 1 => by rw [Mpow, Mpow_one hlog j, Mcfg_one hlog]

end MultiscaleAverages

/-- **The conjugate transpose as a real-linear map** of the complex matrices: the pointwise
conjugate transpose of matrix-valued forms is then a pointwise real-linear map. -/
def starRealLinear : Mat →ₗ[ℝ] Mat where
  toFun := star
  map_add' := star_add
  map_smul' r X := by
    rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]
    rfl

@[simp]
theorem starRealLinear_apply (X : Mat) : starRealLinear X = star X := rfl

/-! ### The block averages of `0`-forms at the trivial configuration -/

namespace SequenceOperators

open MultiscaleAverages RelativeAverage BlockPaths LatticePaths

section Steps

variable {h m k j : ℕ}

/-- **At the trivial configuration the block average is the mean over the block**:
`(Q'(1)λ)(y) = L⁻⁴Σ_{x ∈ B(y)}λ(x)`. -/
theorem QpStep_one_apply (lam : Form0 N (nn h m k j)) (y : Site (nn h m k (j + 1))) :
    QpStep h m k j 1 lam y =
      (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x : Pts h, lam (ofs (up h m k j y) (offP h x)) := by
  rw [QpStep_apply, blockAvg]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (1 : Config N (nn h m k j)) = oneC from rfl, trans_oneC, Ad_one]

/-- **`Q'(1)` commutes with the pointwise real-linear maps**: it is a mean with real weights. -/
theorem QpStep_one_map (f : Mat →ₗ[ℝ] Mat) (lam : Form0 N (nn h m k j)) :
    QpStep h m k j 1 (fun x ↦ f (lam x)) = fun y ↦ f (QpStep h m k j 1 lam y) := by
  funext y
  have e (Z : Mat) :
      (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • Z = ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) • Z := by
    rw [← Complex.coe_smul]
    push_cast
    rfl
  rw [QpStep_one_apply, QpStep_one_apply, e, e, map_smul, map_sum]

/-- **`Q'(1)` reproduces the constants**: the block has `L⁴` points. -/
theorem QpStep_one_const (X : Mat) :
    QpStep h m k j 1 (fun _ ↦ X) = fun _ ↦ X := by
  funext y
  rw [QpStep_one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow,
    inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast (by omega : 2 * h + 1 ≠ 0))), one_smul]

end Steps

section Composites

variable {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **`Q'_j(1)` commutes with the pointwise real-linear maps**, for `log 1 = 0`
(`QpStep_one_map`). -/
theorem Qpcomp_one_map (hlog : log 1 = 0) (f : Mat →ₗ[ℝ] Mat) (lam : Form0 N (nn h m k 0)) :
    ∀ j, Qpcomp h m k inN log 1 j (fun x ↦ f (lam x)) = fun y ↦ f (Qpcomp h m k inN log 1 j lam y)
  | 0 => rfl
  | j + 1 => by
    rw [Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply, Mpow_one hlog,
      Qpcomp_one_map hlog f lam j, QpStep_one_map]

/-- **`Q'_j(1)` reproduces the constants**, for `log 1 = 0` (`QpStep_one_const`). -/
theorem Qpcomp_one_const (hlog : log 1 = 0) (X : Mat) :
    ∀ j, Qpcomp h m k inN log 1 j (fun _ ↦ X) = fun _ ↦ X
  | 0 => rfl
  | j + 1 => by
    rw [Qpcomp_succ, LinearMap.comp_apply, Mpow_one hlog, Qpcomp_one_const hlog X j,
      QpStep_one_const]

end Composites

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **`Q'(1)` of a sequence commutes with the pointwise real-linear maps**, for `log 1 = 0`. -/
theorem Qpseq_one_map (hlog : log 1 = 0) (f : Mat →ₗ[ℝ] Mat)
    (lam : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S inN log 1 (fun x ↦ f (lam x)) = fun y ↦ f (Qpseq S inN log 1 lam y) := by
  funext y
  rw [Qpseq_apply, Qpcomp_one_map hlog]
  rfl

/-- **`Q'(1)` of a sequence commutes with the conjugate transpose**, for `log 1 = 0`
(`Qpseq_one_map` for the real-linear map `starRealLinear`). -/
theorem Qpseq_one_star (hlog : log 1 = 0) (lam : Form0 N (SequenceAverages.N0 S)) :
    Qpseq S inN log 1 (star lam) = star (Qpseq S inN log 1 lam) :=
  Qpseq_one_map S hlog starRealLinear lam

/-- **`Q'(1)` of a sequence reproduces the constants**, for `log 1 = 0`. -/
theorem Qpseq_one_const (hlog : log 1 = 0) (X : Mat) :
    Qpseq S inN log 1 (fun _ ↦ X) = fun _ ↦ X := by
  funext y
  rw [Qpseq_apply, Qpcomp_one_const hlog]

/-! ### The differences and the compressions -/

section Differences

variable {n : ℕ}

/-- **`D_1` commutes with the pointwise real-linear maps** at a real spacing. -/
theorem D0L_one_map (a : ℝ) (f : Mat →ₗ[ℝ] Mat) (l : Form0 N n) :
    D0L (a : ℂ) 1 (fun x ↦ f (l x)) = fun μ x ↦ f (D0L (a : ℂ) 1 l μ x) :=
  funext fun μ ↦ funext fun x ↦ Dfw_one_map a f μ l x

/-- **`D_1^*` commutes with the pointwise real-linear maps** at a real spacing. -/
theorem Ds1L_one_map (a : ℝ) (f : Mat →ₗ[ℝ] Mat) (A : Form1 N n) :
    Ds1L (a : ℂ) 1 (fun μ x ↦ f (A μ x)) = fun x ↦ f (Ds1L (a : ℂ) 1 A x) := by
  funext x
  simp only [Ds1L, LinearMap.coe_mk, AddHom.coe_mk, Ds1, Dbw_one_map, map_sum]

/-- **`D_1` kills the constants.** -/
theorem D0L_one_const (a : ℂ) (X : Mat) : D0L a 1 (fun _ : Site n ↦ X) = 0 := by
  funext μ x
  change a⁻¹ • (Ad ((1 : Config N n) μ x) X - X) = 0
  simp only [Pi.one_apply, Ad_one, sub_self, smul_zero]

/-- **`D_1` commutes with the conjugate transpose** at a real spacing (`D0L_one_map`). -/
theorem D0L_one_star (a : ℝ) (l : Form0 N n) :
    D0L (a : ℂ) 1 (star l) = star (D0L (a : ℂ) 1 l) :=
  D0L_one_map a starRealLinear l

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The compression of `0`-forms commutes with the conjugate transpose**
(`proj_conjTranspose`). -/
theorem piF0_star (ΩD : Set (Site n)) (l : Form0 N n) :
    piF0 hG ΩD (star l) = star (piF0 hG ΩD l) := by
  funext x
  by_cases hx : x ∈ ΩD <;>
    simp [piF0, hx, Matrix.star_eq_conjTranspose, proj_conjTranspose]

/-- **The compression of `1`-forms commutes with the conjugate transpose**
(`proj_conjTranspose`). -/
theorem piF1_star (ΩD : Set (Site n)) (A : Form1 N n) :
    piF1 hG ΩD (star A) = star (piF1 hG ΩD A) := by
  funext μ x
  by_cases hx : x ∈ bondsOf ΩD μ <;>
    simp [piF1, hx, Matrix.star_eq_conjTranspose, proj_conjTranspose]

end Differences

/-! ### The operator `Δ'_𝖺(1)` -/

open SequenceAverages ConcretePairing

/-- The weights `a_y⁴ · 𝖺_{j(y)}a_y^{-2}` of the constraint part of `⟨λ^*, Δ'_𝖺λ⟩`. -/
private lemma constraint_weight_pos {aa : ℝ} (ha : 0 < aa) (y : BPt S) :
    (0 : ℂ) <
      ((y.ay ^ 4 : ℝ) : ℂ) * (((aseq aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) := by
  have := BPt.ay_pos y
  have := aseq_pos ha S.L y.1.1
  exact_mod_cast (by positivity : (0 : ℝ) < y.ay ^ 4 * (aseq aa S.L y.1.1 * (y.ay ^ 2)⁻¹))

/-- **The form of `Δ'_𝖺(1)` on `(λ^*, λ)`** (Core `def:operators`(ii), `eq:constraint-forms`):
`⟨λ^*, Δ'_𝖺(1)λ⟩ = ⟨(D_1λ)^*, D_1λ⟩ + Σ_{y ∈ 𝐁}a_y⁴𝖺_{j(y)}a_y^{-2}tr((Q'λ)(y)^*(Q'λ)(y))`, for
`log 1 = 0`: `D^*` and `Q'^*` are the transposes of `D` and `Q'`, which commute with the conjugate
transpose at `1`. -/
theorem pairForm0_star_DeltaP_one (hlog : log 1 = 0) (aa : ℝ)
    (l : Form0 N (SequenceAverages.N0 S)) :
    pairForm0 ((a0 S : ℝ) : ℂ) (star l) (DeltaP S inN log 1 aa l) =
      pairForm1 ((a0 S : ℝ) : ℂ) (star (D0L ((a0 S : ℝ) : ℂ) 1 l)) (D0L ((a0 S : ℝ) : ℂ) 1 l) +
      wpair (fun y : BPt S ↦ ((y.ay ^ 4 : ℝ) : ℂ) *
          (((aseq aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹))
        (star (Qpseq S inN log 1 l)) (Qpseq S inN log 1 l) := by
  have h1 : pairForm0 ((a0 S : ℝ) : ℂ) (star l)
      (Ds1L ((a0 S : ℝ) : ℂ) 1 (D0L ((a0 S : ℝ) : ℂ) 1 l)) =
      pairForm1 ((a0 S : ℝ) : ℂ) (star (D0L ((a0 S : ℝ) : ℂ) 1 l)) (D0L ((a0 S : ℝ) : ℂ) 1 l) := by
    rw [← D0L_transpose, D0L_one_star]
  have h2 : pairForm0 ((a0 S : ℝ) : ℂ) (star l) (constraintOp0 S inN log 1 aa l) =
      wpair (fun y : BPt S ↦ ((y.ay ^ 4 : ℝ) : ℂ) *
          (((aseq aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹))
        (star (Qpseq S inN log 1 l)) (Qpseq S inN log 1 l) := by
    change pairForm0 ((a0 S : ℝ) : ℂ) (star l) (QpseqStar S inN log 1 (mulW (fun y : BPt S ↦
      ((aseq aa S.L y.1.1 : ℝ) : ℂ) * (((y.ay : ℝ) : ℂ) ^ 2)⁻¹) (Qpseq S inN log 1 l))) = _
    rw [wpair_symm, QpseqStar_spec, ← Qpseq_one_star S hlog]
    simp only [pairB, CriticalConcrete.pairF, wpair_apply, mulW, LinearMap.coe_mk, AddHom.coe_mk,
      smul_mul_assoc, ntr_smul, mul_assoc]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ntr, ntr, Matrix.trace_mul_comm]
  rw [show DeltaP S inN log 1 aa l = Ds1L ((a0 S : ℝ) : ℂ) 1 (D0L ((a0 S : ℝ) : ℂ) 1 l) +
    constraintOp0 S inN log 1 aa l from rfl, map_add, h1, h2]

/-- **`Δ'_𝖺(1)` is definite**: `⟨λ^*, Δ'_𝖺(1)λ⟩ = 0` only for `λ = 0`, for `𝖺 > 0` and
`log 1 = 0`.  Both parts of `pairForm0_star_DeltaP_one` vanish: `D_1λ = 0` makes `λ` constant
(`periodic_of_D0_one_eq_zero`), and `Q'(1)` maps the constant to itself on the nonempty `𝐁`. -/
theorem eq_zero_of_pairForm0_star_DeltaP_one (hlog : log 1 = 0) {aa : ℝ} (ha : 0 < aa)
    {l : Form0 N (SequenceAverages.N0 S)}
    (h : pairForm0 ((a0 S : ℝ) : ℂ) (star l) (DeltaP S inN log 1 aa l) = 0) : l = 0 := by
  rw [pairForm0_star_DeltaP_one S hlog] at h
  have hw := constraint_weight_pos S ha
  obtain ⟨hD, hQ⟩ := (add_eq_zero_iff_of_nonneg (pairForm1_star_self_nonneg _ _)
    (wpair_star_self_nonneg (fun y ↦ (hw y).le) _)).1 h
  have hD := (pairForm1_star_self_eq_zero_iff (a0_pos S)).1 hD
  have hQ := (wpair_star_self_eq_zero_iff hw).1 hQ
  have hc : l = fun _ ↦ l 0 := funext fun x ↦ by
    have := periodic_of_periodic_unit
      (periodic_of_D0_one_eq_zero (Complex.ofReal_ne_zero.2 (a0_pos S).ne') hD) x 0
    rwa [zero_add] at this
  rw [hc, Qpseq_one_const S hlog] at hQ
  rw [hc, congrFun hQ (Classical.arbitrary _)]
  rfl

end SequenceOperators

end CoreLean
