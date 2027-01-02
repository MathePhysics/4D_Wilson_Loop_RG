module

public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
import CoreLean.UnitFormBound
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Mean

/-!
# From a tested defect to its supremum and its Hölder quotient

The defect of the vertex of two runs is small only when it is paired with bounded test functions.
Its Hölder bound turns this into a bound of its supremum: the mean of the defect over a small cube,
transported to one point, is a pairing with a test function, and the transports cost the
oscillation.

## Main statements

* `norm_le_of_tested`: the bound at a point, for any finite set of points and any transports.
* `Cubes.exists_box_subset_box`: every point of a cube lies in a smaller cube inside it.
* `norm_le_of_pair0_tested`: the supremum on a block, at the radius `t = θ^{e/(4+b)}` of the cube.
* `rpow_le_rpow_vertexExp`, `norm_Ad_sub_le_rpow_vertexExp`: the supremum and the Hölder quotient
  have the gain `θ^{γ_u}`, with `γ_u = vertexExp β`.

## Implementation notes

* The smaller cube is one-sided near the boundary of the block, so that the test functions live in
  one block. No condition relates the radius to the lattice spacing: the side is rounded up.
* The pairing is `pair0` with the lattice volume `a⁴`, and the block has side `M a`. The source
  normalises by the volume of the output block, which costs `(a'/a)⁴` from a block of spacing `a'`.
  On the torus all blocks have one spacing (`SeqDom.IsLocalShift.IsTorusStep.scale_eq`), the factor
  is `1`, and the condition of the source on `δ M_w` is not needed.

## References

Supplement `lem:two-run-vertex`, the end of the proof.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks Cubes

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The mean against a test function -/

/-- **From a tested defect to its supremum** (Supplement, the end of the proof of
`lem:two-run-vertex`): a function whose transports to `x` change little on a set `s`, and whose
pairings with the functions on `s` are small, is small at `x`. -/
theorem norm_le_of_tested {ι : Type*} [Fintype ι] (x : ι) (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (W : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η ε : ℝ)
    (hW : ∀ z ∈ s, (W z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hosc : ∀ z ∈ s, ‖Ad (W z) (f z) - f x‖ ≤ η)
    (htest : ∀ v : ι → Matrix (Fin N) (Fin N) ℂ, (∀ z ∉ s, v z = 0) → (∀ z, ‖v z‖ ≤ 1) →
      ‖∑ z, ntr (f z * v z)‖ ≤ ε) :
    ‖f x‖ ≤ η + N * ε / s.card := by
  classical
  have hε : 0 ≤ ε := by simpa [ntr] using htest 0 (by simp) (by simp)
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  set S : Mat := ∑ z ∈ s, Ad (W z) (f z) with hS
  -- The pairing of the sum with a matrix `Z` is the pairing of `f` with the transports of `Z`.
  have hpair (Z : Mat) (hZ : ‖Z‖ ≤ 1) : ‖ntr (Z * S)‖ ≤ ε := by
    have h := htest (fun z ↦ if z ∈ s then Ad (W z)⁻¹ Z else 0)
        (fun z hz ↦ ite_eq_right hz) fun z ↦ by
      split_ifs with hz
      · have hu : (((W z)⁻¹ : (Mat)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          SupportCont.unitary_inv (hW z hz)
        rwa [SupportCont.opNorm_Ad_unitary hu]
      · simp
    convert h using 2
    rw [ntr_mul_comm, hS, Finset.sum_mul, ntr_sum, ← Finset.sum_filter_add_sum_filter_not
      Finset.univ (· ∈ s), Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ s)), add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    · exact Finset.sum_congr rfl fun z hz ↦ by rw [ite_eq_left hz, ntr_Ad_mul]
    · intro z hz
      rw [ite_eq_right (Finset.mem_filter.1 hz).2, mul_zero, ntr, Matrix.trace_zero, mul_zero]
  have hSε : ‖S‖ ≤ N * ε := WalkFamilies.norm_le_of_ntr_le hε fun Z ↦ by
    rcases eq_or_ne Z 0 with rfl | hZ
    · simp [ntr]
    have hZ' : (‖Z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hZ
    have h := hpair ((‖Z‖ : ℂ)⁻¹ • Z) (by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hZ)])
    rwa [Matrix.smul_mul, ntr_smul, norm_mul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_le_iff₀ (norm_pos_iff.2 hZ), mul_comm] at h
  have hmean := Finset.norm_inv_smul_sum_sub_le (𝕜 := ℂ) hs.card_pos rfl hosc
  have hnorm : ‖(s.card : ℂ)⁻¹ • S‖ ≤ N * ε / s.card := by
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    gcongr
  calc ‖f x‖ ≤ ‖(s.card : ℂ)⁻¹ • S - f x‖ + ‖(s.card : ℂ)⁻¹ • S‖ := by
        rw [norm_sub_rev]; exact norm_le_norm_sub_add _ _
    _ ≤ η + N * ε / s.card := add_le_add hmean hnorm

/-! ### One-sided cubes -/

/-- A point of an arc of `M` points lies in an arc of `k ≤ M` points inside it. -/
theorem Cubes.exists_arc_subset_arc {n : ℕ} [NeZero n] {k M : ℕ} (hk : 0 < k) (hkM : k ≤ M)
    {p x : ZMod n} (hx : x ∈ arc p M) : ∃ q, x ∈ arc q k ∧ arc q k ⊆ arc p M := by
  have hi := mem_arc.1 hx
  have hval (i j : ℕ) : ((i : ZMod n) + j).val ≤ i + j := by
    rw [← Nat.cast_add, ZMod.val_natCast]; exact Nat.mod_le _ _
  set j := min (x - p).val (M - k) with hj
  have hjx : j ≤ (x - p).val := min_le_left _ _
  refine ⟨p + j, mem_arc.2 ?_, fun v hv ↦ mem_arc.2 ?_⟩
  · have h : x - (p + j) = (((x - p).val - j : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hjx, ZMod.natCast_zmod_val, sub_sub]
    rw [h, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by omega)
  · have h := hval j (v - (p + j)).val
    rw [ZMod.natCast_zmod_val, show (j : ZMod n) + (v - (p + j)) = v - p by ring] at h
    have := mem_arc.1 hv
    omega

/-- Two points of a cube of side `k` have distance less than `k`, which is sharper by one than
`Cubes.dinf_le_of_mem_box`. -/
theorem Cubes.dinf_lt_of_mem_box {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) {q x z : Site n}
    (hz : z ∈ box q fun _ ↦ k) (hx : x ∈ box q fun _ ↦ k) : dinf z x < k := by
  refine (dinf_lt_iff hk).2 fun μ ↦ ?_
  have h₁ := mem_arc.1 (mem_box.1 hz μ)
  have h₂ := mem_arc.1 (mem_box.1 hx μ)
  have e : z μ - x μ = (((z μ - q μ).val - (x μ - q μ).val : ℤ) : ZMod n) := by
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_sub_sub_cancel_right]
  rw [e]
  exact (cd_intCast_le _).trans_lt (by omega)

/-- **One-sided cubes** (Supplement, the end of the proof of `lem:two-run-vertex`): a point of a
cube of side `M` lies in a cube of any smaller side `k` inside it. -/
theorem Cubes.exists_box_subset_box {n : ℕ} [NeZero n] {k M : ℕ} (hk : 0 < k) (hkM : k ≤ M)
    {p x : Site n} (hx : x ∈ box p fun _ ↦ M) :
    ∃ q : Site n, x ∈ box q (fun _ ↦ k) ∧ box q (fun _ ↦ k) ⊆ box p fun _ ↦ M := by
  choose q hq hsub using fun μ ↦ exists_arc_subset_arc hk hkM (mem_box.1 hx μ)
  exact ⟨q, mem_box.2 hq, fun z hz ↦ mem_box.2 fun μ ↦ hsub μ (mem_box.1 hz μ)⟩

/-! ### The supremum on a block -/

/-- **The supremum of a tested defect on a block** (Supplement, the end of the proof of
`lem:two-run-vertex`). On a cube of `M⁴` sites, of side `M a`, let `f` have the Hölder bound `H` at
the exponent `b` near `x`, and pairings at most `E θ^e (M a)⁴` with the functions bounded by `1`.
The mean over a cube of radius `t M`, `t = θ^{e/(4+b)}`, gives `‖f x‖ ≤ (H + N E) t^b`. -/
theorem norm_le_of_pair0_tested {n : ℕ} [NeZero n] {M : ℕ} (hMn : M ≤ n) {p x : Site n}
    (hx : x ∈ box p fun _ ↦ M) (f : Form0 N n) (W : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {a θ e b H E : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ ≤ 1) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hH : 0 ≤ H)
    (hW : ∀ z ∈ box p fun _ ↦ M, (dinf z x : ℝ) ≤ θ ^ (e / (4 + b)) * M →
      (W z : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hosc : ∀ z ∈ box p fun _ ↦ M, (dinf z x : ℝ) ≤ θ ^ (e / (4 + b)) * M →
      ‖Ad (W z) (f z) - f x‖ ≤ H * (dinf z x / M) ^ b)
    (htest : ∀ v : Form0 N n, (∀ z ∉ box p fun _ ↦ M, v z = 0) → (∀ z, ‖v z‖ ≤ 1) →
      ‖pair0 (a : ℂ) f v‖ ≤ E * θ ^ e * (M * a) ^ 4) :
    ‖f x‖ ≤ (H + N * E) * (θ ^ (e / (4 + b))) ^ b := by
  set t := θ ^ (e / (4 + b)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ _
  have ht1 : t ≤ 1 := Real.rpow_le_one hθ.le hθ' (by positivity)
  have hM : 0 < M := by have := mem_arc.1 (mem_box.1 hx 0); omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  -- The side of the small cube is `t M`, rounded up.
  set k := ⌈t * M⌉₊ with hk
  have hk0 : 0 < k := Nat.ceil_pos.2 (by positivity)
  have hkM : k ≤ M := Nat.ceil_le.2 (mul_le_of_le_one_left hM'.le ht1)
  have htk : t * M ≤ k := Nat.le_ceil _
  obtain ⟨q, hxq, hsub⟩ := exists_box_subset_box hk0 hkM hx
  have hnear : ∀ z ∈ box q fun _ ↦ k, (dinf z x : ℝ) ≤ t * M := fun z hz ↦
    (Nat.lt_ceil.1 (dinf_lt_of_mem_box hk0 hz hxq)).le
  have hcard : ((box q fun _ ↦ k).card : ℝ) = k ^ 4 := by
    rw [card_box]; simp [min_eq_left (hkM.trans hMn)]
  have hE : 0 ≤ E * θ ^ e := by
    have h := htest 0 (by simp) (by simp)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (by positivity)
  have hmain := norm_le_of_tested x _ ⟨x, hxq⟩ f W (H * t ^ b) (E * θ ^ e * M ^ 4)
    (fun z hz ↦ hW z (hsub hz) (hnear z hz))
    (fun z hz ↦ (hosc z (hsub hz) (hnear z hz)).trans (by
      gcongr
      exact (div_le_iff₀ hM').2 (hnear z hz)))
    fun v hv hv1 ↦ by
      have h := htest v (fun z hz ↦ hv z fun h ↦ hz (hsub h)) hv1
      rw [pair0, ← Finset.mul_sum, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le,
        mul_pow, ← mul_assoc, mul_comm (a ^ 4)] at h
      exact le_of_mul_le_mul_right h (by positivity)
  have hexp : θ ^ e = t ^ 4 * t ^ b := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_add ht0, ht, ← Real.rpow_mul hθ.le]
    congr 1
    push_cast
    field_simp
  refine hmain.trans ?_
  rw [hcard, add_mul]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  have h4 : (t * M) ^ 4 ≤ (k : ℝ) ^ 4 := by gcongr
  have hE' : 0 ≤ E := nonneg_of_mul_nonneg_left hE (by positivity)
  calc N * (E * θ ^ e * M ^ 4) = N * E * t ^ b * (t * M) ^ 4 := by rw [hexp]; ring
    _ ≤ N * E * t ^ b * k ^ 4 := by gcongr

/-! ### The exponent `γ_u` -/

/-- `γ_u` is the exponent `η / (4 + β₀)` of the radius times the difference of the exponents. -/
theorem vertexExp_eq (β : ℝ) :
    vertexExp β = oneCubeExp β / (4 + upperExp β) * (upperExp β - β) := by
  rw [vertexExp, mul_div_right_comm]

/-- The bound of the supremum in `norm_le_of_pair0_tested`, at `e = η` and `b = β₀`, has the gain
`θ^{γ_u}` of Supplement `lem:two-run-vertex`. -/
theorem rpow_le_rpow_vertexExp {β θ : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    (θ ^ (oneCubeExp β / (4 + upperExp β))) ^ upperExp β ≤ θ ^ vertexExp β := by
  have h₀ : 0 ≤ oneCubeExp β / (4 + upperExp β) := by
    have : 0 ≤ upperExp β - β := by rw [upperExp]; linarith
    unfold oneCubeExp; positivity
  rw [← Real.rpow_mul hθ.le, vertexExp_eq]
  exact Real.rpow_le_rpow_of_exponent_ge hθ hθ' (by gcongr; linarith)

omit [NeZero N] in
/-- **The Hölder quotient of a tested defect** (Supplement, the end of the proof of
`lem:two-run-vertex`): split at the radius `t = θ^{η/(4+β₀)}`, a Hölder bound at `β₀` and the
bound `K t^{β₀}` of the supremum give the quotient at `β` with the gain `t^{β₀-β} = θ^{γ_u}`. Here
`r` is the distance of the two points in units of the block. -/
theorem norm_Ad_sub_le_rpow_vertexExp {β θ K r : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hθ : 0 < θ)
    (hr : 0 ≤ r) {V : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hV : (V : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : ‖X‖ ≤ K * (θ ^ (oneCubeExp β / (4 + upperExp β))) ^ upperExp β)
    (hY : ‖Y‖ ≤ K * (θ ^ (oneCubeExp β / (4 + upperExp β))) ^ upperExp β)
    (hosc : ‖Ad V Y - X‖ ≤ K * r ^ upperExp β) :
    ‖Ad V Y - X‖ ≤ 2 * K * θ ^ vertexExp β * r ^ β := by
  set t := θ ^ (oneCubeExp β / (4 + upperExp β)) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ _
  have hle : β ≤ upperExp β := by rw [upperExp]; linarith
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hX) (by positivity)
  have hgain : θ ^ vertexExp β = t ^ (upperExp β - β) := by
    rw [ht, ← Real.rpow_mul hθ.le, vertexExp_eq]
  have hsplit {s : ℝ} (hs : 0 ≤ s) : s ^ upperExp β = s ^ β * s ^ (upperExp β - β) := by
    rw [← Real.rpow_add_of_nonneg hs hβ.le (sub_nonneg.2 hle), add_sub_cancel]
  rw [hgain]
  rcases le_total r t with h | h
  · calc ‖Ad V Y - X‖ ≤ K * (r ^ β * r ^ (upperExp β - β)) := hosc.trans_eq (by rw [hsplit hr])
      _ ≤ (2 * K) * (r ^ β * t ^ (upperExp β - β)) := by gcongr; linarith
      _ = _ := by ring
  · calc ‖Ad V Y - X‖ ≤ 2 * (K * t ^ upperExp β) := by
          rw [two_mul]
          exact (norm_sub_le _ _).trans
            (add_le_add (by rwa [SupportCont.opNorm_Ad_unitary hV]) hX)
      _ = (2 * K) * (t ^ β * t ^ (upperExp β - β)) := by rw [hsplit ht0.le]; ring
      _ ≤ (2 * K) * (r ^ β * t ^ (upperExp β - β)) := by gcongr
      _ = _ := by ring

end CoreLean.WilsonLoop
