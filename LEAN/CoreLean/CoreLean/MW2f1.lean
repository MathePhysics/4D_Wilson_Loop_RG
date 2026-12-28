module

public import CoreLean.WalkProductI
public import CoreLean.BlockExtensionFinal
public import CoreLean.MW2e5

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the locality (W2) of a term `Δ^{(2)}_κ`

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv) (l. 10447): the term `Δ^{(2)}_{𝒯_κ𝔰_𝐉}` depends on the quadruple
through `𝒯_κ` and its input `𝔰_𝐉`, and through the configuration in `𝖢^{(2)}(·,·)(c)` at the bonds `c` with
`c₋ ∈ □̃_0⁰`. The core defines the term at the admissible quadruples; (W2) of `IsWalkFamily` asks the locality at all
quadruples, so the term is taken with the second entry restricted to `□̃_m^{r_m+4}`, the set on which `𝒯_κ` reads its
input (FINDINGS, 09 Dec 2026, 08:47). At an admissible quadruple this is the core's term (`deltaTerm_eq_core`, by
(W1) of the family of `𝒯_κ`).
* `C2_region_local`: `𝖢^{(2)}(·,·)(c)` agrees for configurations which agree on the bonds of a set containing the
  region of the level `0` of `c` (the cone step of `C2_small_le`).
* `delta2w_congr_U`: `Δ^{(2)}_w` agrees for configurations at which `𝖢^{(2)}(·,·)(c)` agrees at the bonds with `w(c) ≠ 0`.
* `secondRest`, `secondRest_eqOn`, `RWalk.enl_sub_X`, `deltaTerm`, `deltaTerm_local`, `deltaTerm_eq_core`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete MultiscaleAverages ConcretePairing WalkBridge WalkLocal
  PartitionUnity SFBounds Transports SmallFieldBlocks AxialStraightLattice

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
open RetainedUnit WalkLocalTransports LatticePaths BoxGeometry RelativeAverage BlockFormDirichlet.LayerBump
  AxialReference SFCov in
/-- **`𝖢^{(2)}(·,·)(c)` agrees for configurations which agree on the bonds of a set containing the region of `c`.** -/
lemma C2_region_local (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (U V : Config N (SequenceAverages.N0 S))
    (cb : LBond S) {Q : Set (Site (SequenceAverages.N0 S))}
    (hUV : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = V μ x)
    (hQ : ∀ x, Rg (hS S) cb.scale cb.1.2.2 0 x → img (hS S) (layerChartBase S cb 0) 0 x ∈ Q) :
    remMap S (fun _ => True) logM U cb = remMap S (fun _ => True) logM V cb ∧
      ∀ A B, C2 S (fun _ => True) logM U A B cb = C2 S (fun _ => True) logM V A B cb := by
  set n := cb.scale with hn_def
  set μ := cb.1.2.2 with hμ
  have hnk : n ≤ S.k := cb.property.1
  set c0 := c0Of S (initialFine_inLat S cb) with hc0
  set base := layerChartBase S cb with hbase
  have hb0 : ∀ (x' : Fin 4 → ℤ) (ρ : Fin 4),
      img (hS S) (base 0) 0 (x' + Pi.single ρ 1) = img (hS S) (base 0) 0 x' + unit _ ρ := by
    intro x' ρ
    have hq : ∀ z : Fin 4 → ℤ, qt (hS S) 0 z = z := fun z => by funext σ; simp [qt]
    simp only [img, hq]
    have := ofs_add_single (base 0) x' ρ 1
    rwa [one_smul] at this
  have hb0' : ∀ (x' : Fin 4 → ℤ) (ρ : Fin 4), img (hS S) (base 0) 0 (x' + Lz (hS S) ^ 0 • Pi.single ρ 1) =
      img (hS S) (base 0) 0 x' + unit _ ρ := by
    intro x' ρ
    rw [pow_zero, one_smul]
    exact hb0 x' ρ
  have hcone := coneB_of_region (hS S) S.mT S.k n hnk hn μ c0 (fun κ z => U κ z = V κ z)
    (fun κ x' _ h1 h2 => by
      have hz := hQ x' h1
      have hz' := hQ _ h2
      rw [hb0'] at hz'
      exact hUV κ _ hz hz')
  have hc := crd_ef S hnk (initialFine_inLat S cb)
  rw [ef_initialFine] at hc
  rw [← hc] at hcone
  exact ⟨remMap_cone_local hn U V cb hcone, fun A B => C2_cone_local hn U V cb hcone A B⟩

omit [NeZero N] in
/-- **`Δ^{(2)}_w` agrees for configurations at which `𝖢^{(2)}(·,·)(c)` agrees at the bonds with `w(c) ≠ 0`.** -/
lemma delta2w_congr_U (U V : Config N (SequenceAverages.N0 S)) (w : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ c, w c ≠ 0 → ∀ A B, C2 S (fun _ => True) logM U A B c = C2 S (fun _ => True) logM V A B c) :
    delta2w U w = delta2w V w := by
  have hβ : (C2 S (fun _ => True) logM U).compr₂ (dataFunctional w) =
      (C2 S (fun _ => True) logM V).compr₂ (dataFunctional w) := by
    refine LinearMap.ext fun A => LinearMap.ext fun B => ?_
    show dataFunctional w (C2 S (fun _ => True) logM U A B) = dataFunctional w (C2 S (fun _ => True) logM V A B)
    have hL : pairLB S N w (C2 S (fun _ => True) logM U A B) = pairLB S N w (C2 S (fun _ => True) logM V A B) := by
      simp only [pairLB, CriticalConcrete.pairF, wpair_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : w c = 0
      · simp [hc, ntr]
      · rw [h c hc A B]
    rw [dataFunctional_eq, dataFunctional_eq, hL]
  exact congrArg (fun β => symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β) hβ

open Classical in
/-- **The second entry restricted to a set `E`** (the restriction of `divKind`). -/
def secondRest (E : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N) :
    Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) :=
  (fun μ ν x => if x ∈ E then Φ.K μ ν x else 0, fun x => if x ∈ E then Φ.ψ x else 0,
    fun μ x => if x ∈ E then Φ.p μ x else 0)

omit [NeZero N] in
lemma secondRest_eq_rest (β : ℝ) (E : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N) :
    secondRest E Φ = (divKind (N := N) (S := S) β).rest E (Φ.K, Φ.ψ, Φ.p) := rfl

omit [NeZero N] in
open Classical in
/-- **The restricted second entries agree** for quadruples which agree on a set `X` containing the plaquettes at `E`. -/
lemma secondRest_eqOn {E X : Set (Site (SequenceAverages.N0 S))}
    (hEX : ∀ x ∈ E, ∀ μ ν : Fin 4, x ∈ X ∧ x + unit _ μ ∈ X ∧ x + unit _ ν ∈ X ∧ x + unit _ μ + unit _ ν ∈ X)
    {Φ Φ' : Quad S N} (h : Φ.EqOn Φ' X) : secondRest E Φ = secondRest E Φ' := by
  have hK : (fun μ ν x => if x ∈ E then Φ.K μ ν x else 0) = (fun μ ν x => if x ∈ E then Φ'.K μ ν x else 0) :=
    funext fun μ => funext fun ν => funext fun x => by
      by_cases hx : x ∈ E
      · obtain ⟨h1, h2, h3, h4⟩ := hEX x hx μ ν
        simp only [hx, ↓reduceIte]
        exact h.2.2 μ ν x h1 h2 h3 h4
      · simp only [hx, ↓reduceIte]
  have hψ : (fun x => if x ∈ E then Φ.ψ x else 0) = (fun x => if x ∈ E then Φ'.ψ x else 0) :=
    funext fun x => by
      by_cases hx : x ∈ E
      · simp only [hx, ↓reduceIte]
        exact h.1 x (hEX x hx 0 0).1
      · simp only [hx, ↓reduceIte]
  have hp : (fun μ x => if x ∈ E then Φ.p μ x else 0) = (fun μ x => if x ∈ E then Φ'.p μ x else 0) :=
    funext fun μ => funext fun x => by
      by_cases hx : x ∈ E
      · obtain ⟨h1, h2, -, -⟩ := hEX x hx μ μ
        simp only [hx, ↓reduceIte]
        exact (h.2.1 μ x h1 h2).2
      · simp only [hx, ↓reduceIte]
  unfold secondRest
  rw [hK, hψ, hp]

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

omit [NeZero N] in
/-- The enlargement `□̃^r` of a cube `(□, r')` of a walk, `r ≤ r' + 9`, lies in `X(ω)`. -/
lemma RWalk.enl_sub_X (ω : RWalk hD RW) {c : Cube S hM hR × ℕ} (hc : c ∈ ω.cubes) {r : ℕ} (hr : r ≤ c.2 + 9) :
    enl c.1 r ⊆ ω.X := by
  intro x hx
  unfold RWalk.X
  exact Set.mem_iUnion₂.2 ⟨c, hc, enl_mono c.1 hr hx⟩

omit [NeZero N] in
/-- The plaquettes at the points of `□̃_m^{r_m+4}` of the last cube lie in `X(ω)`. -/
lemma last_plaquettes_sub_X (hM3 : 3 ≤ S.mM) (ω : RWalk hD RW) :
    ∀ x ∈ enl ω.last.1 (ω.last.2 + 4), ∀ μ ν : Fin 4, x ∈ ω.X ∧ x + unit _ μ ∈ ω.X ∧ x + unit _ ν ∈ ω.X ∧
      x + unit _ μ + unit _ ν ∈ ω.X := by
  intro x hx μ ν
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp : (1 : ℝ) ≤ 2 * (S.L : ℝ) ^ ((ω.last.1.1 : ℕ) + 2) := by
    have := one_le_pow₀ (n := (ω.last.1.1 : ℕ) + 2) hL1
    linarith
  have hsub := RWalk.enl_sub_X ω ω.last_mem (r := ω.last.2 + 6) (by omega)
  have hx1 : x ∈ enl ω.last.1 (ω.last.2 + 6) := enl_mono _ (by omega) hx
  have nb : ∀ (z : Site (SequenceAverages.N0 S)) (r : ℕ) (κ : Fin 4), z ∈ enl ω.last.1 r →
      z + unit _ κ ∈ enl ω.last.1 (r + 1) := fun z r κ hz =>
    enl_succ_of_dinf hM3 hz ((by exact_mod_cast dinf_add_unit z κ : (Blocks.dinf (z + unit _ κ) z : ℝ) ≤ 1).trans hp)
  have h5μ := nb x _ μ hx
  have h5ν := nb x _ ν hx
  have h6 := nb _ _ ν h5μ
  exact ⟨hsub hx1, hsub (enl_mono _ (by omega) h5μ), hsub (enl_mono _ (by omega) h5ν), hsub h6⟩

/-- **A term `Δ^{(2)}_κ`**: `A ↦ Δ^{(2)}_{𝒯_κ𝔰}A` with the second entry `𝔰` restricted to `□̃_m^{r_m+4}`. -/
def deltaTerm (ω : RWalk hD RW)
    (KT : Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) (Φ : Quad S N) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap (delta2w Φ.U (KT Φ (secondRest (enl ω.last.1 (ω.last.2 + 4)) Φ)))

omit [NeZero N] in
/-- **(W2) locality of a term**: it agrees for quadruples which agree on `X(ω)`, if `𝒯_κ` does and its output
vanishes at the bonds with `c₋ ∉ □̃_0⁰`. -/
lemma deltaTerm_local (hM3 : 3 ≤ S.mM) (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (ω : RWalk hD RW)
    {KT : Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hloc : ∀ Φ Φ', Φ.EqOn Φ' ω.X → KT Φ = KT Φ')
    (hvan : ∀ Φ s (c : LBond S), cm c ∉ enl ω.first.1 0 → KT Φ s c = 0)
    (Φ Φ' : Quad S N) (h : Φ.EqOn Φ' ω.X) : deltaTerm ω KT Φ = deltaTerm ω KT Φ' := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hq0 : (toDomainsDirichlet S hM hR hD).InD ω.first.1 := (ω.mem _ ω.first_mem).1
  unfold deltaTerm
  rw [secondRest_eqOn (last_plaquettes_sub_X hM3 ω) h, hloc Φ Φ' h]
  congr 1
  refine delta2w_congr_U _ _ _ fun c hc A B => ?_
  have hcm : cm c ∈ enl ω.first.1 0 := by
    by_contra hcm
    exact hc (hvan Φ' _ c hcm)
  have hsc : c.scale ≤ (ω.first.1.1 : ℕ) + 1 := layer_scale_cube hD hM3 hRM2 hq0 c (by norm_num) hcm
  refine (C2_region_local hn Φ.U Φ'.U c (Q := ω.X) (fun μ x hx hx' => (h.2.1 μ x hx hx').1)
    fun x hx => ?_).2 A B
  refine RWalk.enl_sub_X ω ω.first_mem (r := 1) (by omega) ?_
  apply enl_succ_of_dinf hM3 hcm
  refine (layer_region_dinf c x hx).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by norm_num)

omit [NeZero N] in
/-- **At an admissible quadruple a term is the core's term** `Δ^{(2)}_{𝒯_κ𝔰_𝐉}`, by (W1) of the family of `𝒯_κ`. -/
lemma deltaTerm_eq_core (β : ℝ) (ω : RWalk hD RW)
    {KT : Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)} {Φ : Quad S N}
    (hread : ∀ s, KT Φ s = KT Φ ((divKind (N := N) (S := S) β).rest (enl ω.last.1 (ω.last.2 + 4)) s)) :
    deltaTerm ω KT Φ = LinearMap.toContinuousLinearMap (delta2w Φ.U (KT Φ (Φ.K, Φ.ψ, Φ.p))) := by
  unfold deltaTerm
  rw [hread (Φ.K, Φ.ψ, Φ.p), secondRest_eq_rest β]

end WalkFamilies
end CoreLean

end
