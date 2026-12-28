module

public import CoreLean.FBoxBound
public import CoreLean.UnitLocalFieldProof
public import CoreLean.WalkBondAd
public import CoreLean.BlockInverseSpacing
public import CoreLean.LocalUnitsProof
public import CoreLean.RetainedUnitCircCompare
public import CoreLean.RelativeAverageG
public import CoreLean.WalkLocalDomains

@[expose] public section

/-! # The configuration of a small quadruple at the plaquettes of a cube

The proof of `lem:remainder-local`, "The action as a sum over the cubes": "On a fixed small ball the change of holonomy is
at most `C(a₀/a_j)²` by Lemma `small-plaquettes`"; `fBox_bound` asks at the first corners `x` of the plaquettes of the
cube of the step that the transports of the bonds at `x` have `‖Ad^{±1}‖ ≤ 2` and that the plaquettes are within
`α(a₀/a(x))²` of `id`, `a(x) = max(a₀, a_{j(x)}/L)`. At a quadruple in `QSmall c 9 q`, small on `□̃⁹` at the scale `j` of
`q`, and a site `x ∈ □̃⁵`:
* the configuration is `e^{iB}U₀` on the bonds of `□̃⁹`, with `U₀ ∈ G` there (`U₀` is a gauge transform of `e^{iA}`,
  `A ∈ 𝔤`) and `L^j‖B‖ ≤ α₁`, so `‖Ad^{±1}‖ ≤ 2` (`Ad_bond_le`);
* the plaquette at `x` lies in `□̃⁹` and is that of `e^{iB}U₀'` with `U₀'` equal to `U₀` on the bonds of `□̃⁹` and to
  `id` elsewhere, a `G`-field, so `|𝐔(∂p) − 1| ≤ 10(α + α₁)L^{-2j}` (`smallWith_plaq_moved`);
* `j(x) ≤ j + 1` (`sc_le_of_near10`), so `a(x) ≤ a₀L^j` and `L^{-2j} ≤ (a₀/a(x))²` (`cube_plaq_small`).
* `mem_enl9_of_corner`, `cube_plaq_small`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The corners of a plaquette at a site of `□̃⁵` lie in `□̃⁹`.** -/
lemma mem_enl9_of_corner (q : Cube S hM hR) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q 5)
    {z : Site (SequenceAverages.N0 S)} (hz : dist (S.ef z) (S.ef x) ≤ 2 * SequenceAverages.a0 S) : z ∈ enl q 9 := by
  have hx' : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1 := hx
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
  have ha : SequenceAverages.a0 S ≤ sM S q.1 := by
    have h1 : SequenceAverages.a0 S ≤ sp S.L S.k (q.1 : ℕ) := by
      have e : sp S.L S.k (q.1 : ℕ) = (S.L : ℝ) ^ (q.1 : ℕ) * SequenceAverages.a0 S := rfl
      rw [e]
      have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by exact_mod_cast S.Lpos)
      have := SequenceAverages.a0_pos S
      nlinarith
    have h2 : sp S.L S.k (q.1 : ℕ) ≤ sM S q.1 := by
      unfold sM
      have hL : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
      have := Lattices.sp_pos (k := S.k) S.Lpos (q.1 : ℕ)
      nlinarith
    exact h1.trans h2
  have ht := dist_triangle (S.ef z) (S.ef x) (cubeC hM hR (q := q))
  have hs0 : 0 ≤ sM S q.1 := (sM_pos (S := S) q.1).le
  push_cast at hx' ⊢
  linarith

/-- **A small quadruple at the plaquettes of a site of a cube**: the transports of the bonds at `x` have
`‖Ad^{±1}‖ ≤ 2`, and the plaquettes at `x` are within `10c(a₀/a(x))²` of `id`. -/
theorem cube_plaq_small (hN : 1 ≤ N) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    {c : ℝ} (hcN : Real.sqrt N * (10 * c) ≤ 1 / 512) (hc4 : c ≤ 1 / 512)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q 5) (μ ν : Fin 4) :
    (∀ Z : Mat, ‖Ad (Φ.U μ x) Z‖ ≤ 2 * ‖Z‖) ∧
      hs (((plaq Φ.U μ ν x : GLN) : Mat) - 1) ≤ 10 * c * (SequenceAverages.a0 S / plaqUnit (S := S) x) ^ 2 := by
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB, hSW⟩ := hΦ
  set Q := enl (S := S) q 9 with hQd
  set j : ℕ := (q.1 : ℕ) with hjd
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have ha0 := SequenceAverages.a0_pos S
  -- the corners
  have hmem : ∀ z : Site (SequenceAverages.N0 S), dist (S.ef z) (S.ef x) ≤ 2 * SequenceAverages.a0 S → z ∈ Q :=
    fun z hz => mem_enl9_of_corner q hx hz
  have hdu : ∀ (z : Site (SequenceAverages.N0 S)) (ρ : Fin 4), dist (S.ef (z + unit _ ρ)) (S.ef z) ≤
      SequenceAverages.a0 S := fun z ρ => dist_ef_add_unit z ρ
  have h0 : x ∈ Q := hmem x (by rw [dist_self]; positivity)
  have h1 : ∀ ρ, x + unit _ ρ ∈ Q := fun ρ => hmem _ ((hdu x ρ).trans (by linarith))
  have h2 : ∀ ρ ρ', x + unit _ ρ + unit _ ρ' ∈ Q := fun ρ ρ' => hmem _ (by
    have e1 := hdu (x + unit _ ρ) ρ'
    have e2 := hdu x ρ
    have := dist_triangle (S.ef (x + unit _ ρ + unit _ ρ')) (S.ef (x + unit _ ρ)) (S.ef x)
    linarith)
  -- `U₀ ∈ G` on the bonds of `□̃⁹`
  obtain ⟨A, v, hv, hA, hB'', hgauge, hval, hdiff⟩ := hSW
  have hU0G : ∀ ρ z, z ∈ Q → z + unit _ ρ ∈ Q → U0 ρ z ∈ G.carrier := by
    intro ρ z hz hz'
    have e := hgauge ρ z hz hz'
    have hexp : expU (Complex.I • A ρ z) ∈ G.carrier := RelativeAverage.exp_mem_of_lie G (hA ρ z)
    have hU : U0 ρ z = (v z)⁻¹ * expU (Complex.I • A ρ z) * v (z + unit _ ρ) := by
      rw [← e]
      simp only [Config.gauge]
      group
    rw [hU]
    exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hv z)) hexp) (hv _)
  -- the transports
  have hB4 : ‖B μ x‖ ≤ 1 / 4 := by
    have h := (hval μ x h0 (h1 μ)).2
    have : ‖B μ x‖ ≤ (S.L : ℝ) ^ j * ‖B μ x‖ := le_mul_of_one_le_left (norm_nonneg _) hL1
    linarith
  have hUx : Φ.U μ x = AverageHolo.moveC U0 B μ x := hUB μ x h0 (h1 μ)
  refine ⟨fun Z => ?_, ?_⟩
  · rw [hUx]
    exact (Ad_bond_le (G.unitary _ (hU0G μ x h0 (h1 μ))) hB4 Z).1
  -- the plaquette, through the `G`-field equal to `U₀` on the bonds of `□̃⁹`
  set U0' : Config N (SequenceAverages.N0 S) := fun ρ z => if z ∈ Q ∧ z + unit _ ρ ∈ Q then U0 ρ z else 1 with hU0'd
  have hU0'G : LatticeKappa.IsGField G U0' := by
    intro ρ z
    simp only [hU0'd]
    split_ifs with h
    · exact hU0G ρ z h.1 h.2
    · exact G.carrier.one_mem
  have hU0'eq : ∀ ρ z, z ∈ Q → z + unit _ ρ ∈ Q → U0' ρ z = U0 ρ z := fun ρ z hz hz' => by
    simp only [hU0'd, if_pos (And.intro hz hz')]
  have hSW' : SmallWith G S j Q U0' B α α₁ := by
    refine ⟨A, v, hv, hA, hB'', fun ρ z hz hz' => ?_, hval, fun ρ ρ' ρ'' z hz hz1 hz2 hz3 hz4 => ?_⟩
    · have e := hgauge ρ z hz hz'
      simp only [Config.gauge] at e ⊢
      rw [hU0'eq ρ z hz hz']
      exact e
    · rw [hU0'eq ρ' z hz hz3]
      exact hdiff ρ ρ' ρ'' z hz hz1 hz2 hz3 hz4
  have hα512 : α ≤ 1 / 512 := by linarith
  have hα₁512 : α₁ ≤ 1 / 512 := by linarith
  have hαN : Real.sqrt N * (10 * α) ≤ 1 / 512 := by
    have hN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have : Real.sqrt N * (10 * α) ≤ Real.sqrt N * (10 * c) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0
    linarith
  have hplaq := smallWith_plaq_moved G hN hU0'G (smallWith_plaqWith G hN hSW' hα hα512) hα hα₁ hαN hα₁512 μ ν x
    h0 (h1 μ) (h1 ν) (h2 μ ν)
  have hpc : plaq Φ.U μ ν x = plaq (AverageHolo.moveC U0' B) μ ν x := by
    refine plaq_congr fun ρ z hb => ?_
    have hzQ : z ∈ Q ∧ z + unit _ ρ ∈ Q := by
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h0, h1 _⟩
      · exact ⟨h1 _, h2 _ _⟩
      · exact ⟨h1 _, by rw [add_right_comm]; exact h2 _ _⟩
      · exact ⟨h0, h1 _⟩
    rw [hUB ρ z hzQ.1 hzQ.2]
    simp only [AverageHolo.moveC, hU0'eq ρ z hzQ.1 hzQ.2]
  rw [hpc]
  refine hplaq.trans ?_
  -- the units: `L^{-2j} ≤ (a₀/a(x))²`
  have hsc : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by
    have h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1 := hx
    have h0 := sM_pos (S := S) q.1
    push_cast at h
    linarith only [h, h0])
  have hpu : plaqUnit (S := S) x ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ j := by
    unfold plaqUnit
    refine max_le (le_mul_of_one_le_right ha0.le hL1) ?_
    unfold vectorBlockSpacing
    have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    rw [div_le_iff₀ hL0]
    have : (S.L : ℝ) ^ S.toDomSeq.sc x ≤ (S.L : ℝ) ^ (j + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hsc
    rw [pow_succ] at this
    nlinarith
  have hpu0 : 0 < plaqUnit (S := S) x := lt_of_lt_of_le ha0 (le_max_left _ _)
  have hratio : (((S.L : ℝ) ^ 2)⁻¹) ^ j ≤ (SequenceAverages.a0 S / plaqUnit (S := S) x) ^ 2 := by
    have e : (((S.L : ℝ) ^ 2)⁻¹) ^ j = (SequenceAverages.a0 S / (SequenceAverages.a0 S * (S.L : ℝ) ^ j)) ^ 2 := by
      rw [div_mul_eq_div_div, div_self ha0.ne', one_div, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    have hd : SequenceAverages.a0 S / (SequenceAverages.a0 S * (S.L : ℝ) ^ j) ≤
        SequenceAverages.a0 S / plaqUnit (S := S) x := div_le_div_of_nonneg_left ha0.le hpu0 hpu
    exact pow_le_pow_left₀ (by positivity) hd 2
  have hcc : 10 * (α + α₁) ≤ 10 * c := by linarith
  calc 10 * (α + α₁) * (((S.L : ℝ) ^ 2)⁻¹) ^ j ≤ 10 * c * (((S.L : ℝ) ^ 2)⁻¹) ^ j :=
        mul_le_mul_of_nonneg_right hcc (by positivity)
    _ ≤ 10 * c * (SequenceAverages.a0 S / plaqUnit (S := S) x) ^ 2 :=
        mul_le_mul_of_nonneg_left hratio (by linarith)

end WalkFamilies
end CoreLean
