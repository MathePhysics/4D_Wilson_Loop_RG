module

public import CoreLean.SA2b
public import CoreLean.ParamBackground

@[expose] public section

/-!
# `prop:parameter-field`: the force `𝔣₀ = G̃(s)π_Z𝐉`

(T3) bounds `G̃π_Z f_𝔰` for sources which vanish outside the enlargement `Z̃` of `Z`. The current `f_𝔰` on the bonds of
`Z` reads the source within one bond, at points of `Z̃`, so that the source of the quadruple may be cut off outside
`Z̃` (`compress_source_trunc`); the norms of the data on `Z̃` read it on `Z̃` only (`sourceNorm_trunc`). So
`‖G̃π_Z𝐉‖_{w,β} ≤ B‖(K, ψ, p)‖_{Z̃,w,β}` (`force_bound`; the core, proof of `prop:parameter-field`, "(iii), (v), and
(vii)": "by (T3) with the weight 1 and (b), `‖𝔣₀‖_{1,β} ≤ 3B_sγ''`").
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- The source cut off outside a set. -/
def srcTrunc (Y : Set Torus) (s : Src) : Src :=
  (fun i j x => if S.ef x ∈ Y then s.1 i j x else 0, fun x => if S.ef x ∈ Y then s.2.1 x else 0,
    fun i x => if S.ef x ∈ Y then s.2.2 i x else 0)

/-- The cut-off source is a source of the triple on `Y` if its forms take values in `𝔤^c` on `Y`, `K` antisymmetric. -/
theorem srcTrunc_lie {G : GaugeGroup N} (hG : G.LieInput) {Y : Set Torus} {s : Src}
    (hK : ∀ i j x, S.ef x ∈ Y → s.1 i j x ∈ G.lieC ∧ s.1 i j x = -s.1 j i x)
    (hψ : ∀ x, S.ef x ∈ Y → s.2.1 x ∈ G.lieC) (hp : ∀ i x, S.ef x ∈ Y → s.2.2 i x ∈ G.lieC) :
    RetainedTripleSetLieSource (G := G) Y (srcTrunc Y s) := by
  have h0 : (0 : Mat) ∈ G.lieC := (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  refine ⟨⟨fun i j x => ?_, fun i j x => ?_, fun x => ?_, fun i x => ?_⟩, fun x hx => ?_⟩
  · by_cases h : S.ef x ∈ Y <;> simp only [srcTrunc, h, ite_true, ite_false]
    · exact (hK i j x h).1
    · exact h0
  · by_cases h : S.ef x ∈ Y <;> simp only [srcTrunc, h, ite_true, ite_false, neg_zero]
    exact (hK i j x h).2
  · by_cases h : S.ef x ∈ Y <;> simp only [srcTrunc, h, ite_true, ite_false]
    · exact hψ x h
    · exact h0
  · by_cases h : S.ef x ∈ Y <;> simp only [srcTrunc, h, ite_true, ite_false]
    · exact hp i x h
    · exact h0
  · simp [srcTrunc, hx]

/-- The points within one bond of a point of `Z` lie in the enlargement of `Z`. -/
theorem near_mem_enlargement {Z : Set Torus} {x y : Fine} (hx : S.ef x ∈ Z)
    (hy : dist (S.ef y) (S.ef x) ≤ SequenceAverages.a0 S) : S.ef y ∈ retainedTripleSetEnlargement Z := by
  refine ⟨S.ef x, hx, hy.trans ?_⟩
  have h0 : SequenceAverages.a0 S = sp S.L S.k 0 := by unfold sp; simp [SequenceAverages.a0]
  rw [h0]
  have h1 : sp S.L S.k 0 ≤ sp S.L S.k ((S.toContSeq).D.scale (S.ef x) + 1) := sp_le_of_le (Nat.zero_le _)
  have h2 := (Lattices.sp_pos (k := S.k) S.Lpos 0).le
  linarith only [h1, h2]

/-- **The current on the bonds of `Z` reads the source on the enlargement of `Z`.** -/
theorem compress_source_trunc {G : GaugeGroup N} (hG : G.LieInput) (Z : Set Torus)
    (V : Config N (SequenceAverages.N0 S)) (s : Src) :
    retainedTripleCompress hG Z (retainedTripleSource V (srcTrunc (retainedTripleSetEnlargement Z) s)) =
      retainedTripleCompress hG Z (retainedTripleSource V s) := by
  apply Subtype.ext
  funext μ x
  show piF1 hG (S.ef ⁻¹' Z) _ μ x = piF1 hG (S.ef ⁻¹' Z) _ μ x
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Z) μ
  · have hx0 : S.ef x ∈ Z := hx.1
    have hin : ∀ y, dist (S.ef y) (S.ef x) ≤ SequenceAverages.a0 S → S.ef y ∈ retainedTripleSetEnlargement Z :=
      fun y hy => near_mem_enlargement hx0 hy
    have hxx : S.ef x ∈ retainedTripleSetEnlargement Z := hin x (by rw [dist_self]; exact (SequenceAverages.a0_pos S).le)
    have hxm : ∀ ν, S.ef (x - unit _ ν) ∈ retainedTripleSetEnlargement Z := fun ν =>
      hin _ (by rw [dist_comm]; exact dist_ef_sub_unit x ν)
    have hxp : S.ef (x + unit _ μ) ∈ retainedTripleSetEnlargement Z := hin _ (dist_ef_add_unit x μ)
    have hcur : retainedTripleSource V (srcTrunc (retainedTripleSetEnlargement Z) s) μ x =
        retainedTripleSource V s μ x := by
      simp only [retainedTripleSource, landauDivergenceCurrent, Ds2, D0, Dbw, Dfw, Pi.add_apply, srcTrunc,
        hxx, hxp, hxm, ite_true]
    simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx, hcur]
  · simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hx]

/-- The local Hölder norm on `Y` reads its argument on `Y` only. -/
theorem retainedTripleSetHolder_congr {ι : Type} {Y : Set Torus} (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (β σ : ℝ) {f f' : ι → Fine → Mat} (h : ∀ i z, S.ef z ∈ Y → f i z = f' i z) :
    retainedTripleSetHolder Y V w β σ f = retainedTripleSetHolder Y V w β σ f' := by
  unfold retainedTripleSetHolder
  refine iSup_congr fun y => ?_
  dsimp only
  have h1 : {t | ∃ i x, x ∈ {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧ t = ‖f i x‖} =
      {t | ∃ i x, x ∈ {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧ t = ‖f' i x‖} := by
    ext t
    constructor
    · rintro ⟨i, x, hx, rfl⟩; exact ⟨i, x, hx, by rw [h i x hx.1]⟩
    · rintro ⟨i, x, hx, rfl⟩; exact ⟨i, x, hx, by rw [h i x hx.1]⟩
  have h2 : {t | ∃ i x x' path, x ∈ {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧
      x' ∈ {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) * ‖Ad (V.hol path) (f i x') - f i x‖} =
      {t | ∃ i x x' path, x ∈ {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧
      x' ∈ {z | S.ef z ∈ Y ∧ Blocks.dinf y.1 z < S.L ^ S.toDomSeq.sc y.1} ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) * ‖Ad (V.hol path) (f' i x') - f' i x‖} := by
    ext t
    constructor
    · rintro ⟨i, x, x', p, hx, hx', hne, hd, hs, rfl⟩
      exact ⟨i, x, x', p, hx, hx', hne, hd, hs, by rw [h i x hx.1, h i x' hx'.1]⟩
    · rintro ⟨i, x, x', p, hx, hx', hne, hd, hs, rfl⟩
      exact ⟨i, x, x', p, hx, hx', hne, hd, hs, by rw [h i x hx.1, h i x' hx'.1]⟩
  rw [h1, h2]

/-- The value norm on `Y` reads its argument on `Y` only. -/
theorem retainedTripleSetValue_congr {ι : Type} {Y : Set Torus} (w : Bp S → ℝ) (σ : ℝ) {f f' : ι → Fine → Mat}
    (h : ∀ i z, S.ef z ∈ Y → f i z = f' i z) :
    retainedTripleSetValue Y w σ f = retainedTripleSetValue Y w σ f' := by
  unfold retainedTripleSetValue
  congr 1
  ext t
  constructor
  · rintro ⟨i, x, hx, rfl⟩; exact ⟨i, x, hx, by rw [h i x hx]⟩
  · rintro ⟨i, x, hx, rfl⟩; exact ⟨i, x, hx, by rw [h i x hx]⟩

/-- **The norms of the data on `Y` do not see the cut-off.** -/
theorem sourceNorm_trunc {Y : Set Torus} (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (β : ℝ) (s : Src) :
    retainedTripleSetSourceNorm Y V w β (srcTrunc Y s) = retainedTripleSetSourceNorm Y V w β s := by
  unfold retainedTripleSetSourceNorm
  rw [retainedTripleSetHolder_congr V w β (-2) (f' := fun i : Fin 4 × Fin 4 => s.1 i.1 i.2)
      (fun i z hz => by simp only [srcTrunc, hz, ite_true]),
    retainedTripleSetHolder_congr V w β (-2) (f' := fun _ : Unit => s.2.1)
      (fun i z hz => by simp only [srcTrunc, hz, ite_true]),
    retainedTripleSetValue_congr w (-3) (f' := s.2.2) (fun i z hz => by simp only [srcTrunc, hz, ite_true])]

/-- **The force bound** (T3) for the source of a quadruple with values in `𝔤^c` on the enlargement of `Z`. -/
theorem force_bound {G : GaugeGroup N} (hG : G.LieInput) {Z : Set Torus} {V : Config N (SequenceAverages.N0 S)}
    {op : RetainedTripleSetOperators (S := S) hG Z} {β B θ : ℝ}
    (hOps : RetainedTripleSetOperatorBounds hG Z V op β B θ) {w : Bp S → ℝ} (hw : landauWeightOfRate θ w)
    {s : Src}
    (hK : ∀ i j x, S.ef x ∈ retainedTripleSetEnlargement Z → s.1 i j x ∈ G.lieC ∧ s.1 i j x = -s.1 j i x)
    (hψ : ∀ x, S.ef x ∈ retainedTripleSetEnlargement Z → s.2.1 x ∈ G.lieC)
    (hp : ∀ i x, S.ef x ∈ retainedTripleSetEnlargement Z → s.2.2 i x ∈ G.lieC) :
    retainedTripleResponseNorm V w β (op.green (retainedTripleCompress hG Z (retainedTripleSource V s))).val ≤
      B * retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V w β s := by
  rw [← compress_source_trunc hG Z V s, ← sourceNorm_trunc V w β s]
  exact hOps.response w hw _ (srcTrunc_lie hG hK hψ hp)

end WalkFamilies
end CoreLean
