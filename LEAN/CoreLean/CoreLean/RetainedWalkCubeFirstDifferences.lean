import CoreLean.RetainedWalkCube
import CoreLean.WalkVectorDirichletHolderValue
import CoreLean.ShortestExists

/-! The Hölder estimate from signed first differences on a walk cube. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SequenceAverages Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "K[" p "]" => S.L ^ S.toDomSeq.sc (p : Bp S).1

/-- The scalar cutoff seminorm bounds its ordinary modulus of continuity. -/
theorem walkCubeCutoffHolder_modulus (i : ℕ) (β : ℝ) (φ : Fine → ℝ)
    (x x' : Fine) (hd : Blocks.d1 x x' ≤ S.L ^ i) :
    |φ x' - φ x| ≤ walkCubeCutoffHolder i β φ *
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ β := by
  have hH : 0 ≤ walkCubeCutoffHolder i β φ := holderNorm_nonneg
  by_cases hne : x = x'
  · subst x'
    rw [sub_self, abs_zero]
    exact mul_nonneg hH (by positivity)
  obtain ⟨γ, hγ⟩ := exists_shortest x x'
  have h := norm_sub_le_holderNorm (U := RelativeAverage.oneC (N := 1))
    (f := fun (_ : Unit) z => (φ z : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (β := β) S.Lpos () hne hd hγ
  rw [Ad_smul_one, ← sub_smul, norm_smul, norm_one, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [walkCubeCutoffHolder, mul_comm] using h

private theorem bondDiff_eq_physicalSignedDiff (U : Config N (SequenceAverages.N0 S))
    (f : Fine → Mat) (b : Bnd) :
    bondDiff U f b = (a0 S : ℂ) • signedDiff b.pos (a0 S : ℂ) U b.dir f b.site := by
  have ha : (a0 S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (a0_pos S).ne'
  rcases b with ⟨x, i, e⟩
  cases e <;> simp only [bondDiff, Bond.plus, Config.val, signedDiff, Bool.false_eq_true, ite_true,
    ite_false, Dfw, Dbw, smul_smul, mul_inv_cancel₀ ha, one_smul]

private theorem dinf_le_two_radius_of_start
    (p : Bp S) {x : Fine} (hx : Blocks.dinf x p.1 < K[p]) {γ : List Bnd} (hγ : IsPath x γ)
    (hLen : γ.length ≤ K[p]) {b : Bnd} (hb : b ∈ γ) :
    Blocks.dinf b.site p.1 ≤ 2 * K[p] := by
  have hdist := Blocks.dinf_triangle b.site x p.1
  have hs := Blocks.dinf_le_d1 x b.site
  rw [Blocks.dinf_comm x b.site] at hs
  have hl := (path_ends hγ b hb).1
  omega

set_option maxHeartbeats 1200000 in
/-- A path of at most one block spacing from either end of the cutoff
has transport norm at most two. -/
theorem retained_walk_cube_vector_block_transports
    {U V : Config N (SequenceAverages.N0 S)} {j : ℕ} {c : Tor (ellT S.L S.mT)}
    {c_sf δ Ch : ℝ} (hPath : RetainedWalkCubePathBounds U V j c c_sf)
    (hNear : ∀ p : Bp S, p.1 ∈ tcube S j c 0 → RetainedWalkCubeNeighbourhood j c δ Ch p p)
    (p : Bp S) (hp : p.1 ∈ tcube S j c 0) : VectorBlockTransports S U p 2 := by
  intro x γ hx hγ hLen Z
  have hx' : Blocks.dinf x p.1 ≤ 2 * K[p] := by
    rcases hx with hx | hx
    · omega
    · have h := Blocks.dinf_triangle x (pend x γ) p.1
      have hs := Blocks.dinf_le_d1 x (pend x γ)
      have hl := d1_pend_le hγ
      omega
  have hγ₅ (b : Bnd) (hb : b ∈ γ) : b.site ∈ tcube S j c 5 ∧ b.plus ∈ tcube S j c 5 := by
    have ht := path_ends hγ b hb
    have hpoint (z : Fine) (hz : Blocks.d1 x z ≤ γ.length) : z ∈ tcube S j c 5 := by
      have htri := Blocks.dinf_triangle z x p.1
      have hdist := Blocks.dinf_le_d1 x z
      rw [Blocks.dinf_comm x z] at hdist
      have hnear : Blocks.dinf z p.1 ≤ 4 * K[p] := by omega
      exact tcube_mono S j c (by decide : 1 ≤ 5) (walkCube_near_region (hNear p hp) p hp hnear)
    exact ⟨hpoint b.site ht.1, hpoint b.plus ht.2⟩
  have hScale₀ := (hNear p hp).2.2.2.1
  have hScale : (S.L : ℝ) ^ S.toDomSeq.sc p.1 ≤ S.L * (S.L : ℝ) ^ j := by
    change a0 S * (S.L : ℝ)^S.toDomSeq.sc p.1 ≤ (S.L : ℝ) * ((S.L : ℝ)^j * a0 S) at hScale₀
    apply le_of_mul_le_mul_right _ (a0_pos S)
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hScale₀
  have hLen' : (γ.length : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by exact_mod_cast hLen
  exact ((hPath x γ hγ hγ₅ Z).2.2.1 (hLen'.trans hScale)).1

set_option maxHeartbeats 2500000 in
/-- The cutoff Hölder estimate with the manuscript's coefficient three. -/
theorem retained_walk_cube_first_differences [NeZero N]
    {U V : Config N (SequenceAverages.N0 S)} {ΩD : Set (Tor (ellT S.L S.mT))}
    {j : ℕ} {c : Tor (ellT S.L S.mT)} {c_sf δ Ch : ℝ}
    (hPath : RetainedWalkCubePathBounds U V j c c_sf)
    (hNear : ∀ p : Bp S, p.1 ∈ tcube S j c 0 → RetainedWalkCubeNeighbourhood j c δ Ch p p) :
    RetainedWalkCubeFirstDifferences U ΩD j c := by
  intro p hp β hβ hβ₁ φ f t ht hφ _ hValue hDiff
  let i := S.toDomSeq.sc p.1
  let H := walkCubeCutoffHolder i β φ
  let v : Form1 N (SequenceAverages.N0 S) := fun _ => f
  have hH : 0 ≤ H := holderNorm_nonneg
  have hK : 0 < aB S p := aB_pos S p
  have hTrans := retained_walk_cube_vector_block_transports hPath hNear p hp
  have hNearPair (x x' : Fine) (hx : Blocks.dinf x p.1 < K[p])
      (hd : Blocks.d1 x x' ≤ K[p]) : Blocks.dinf x' p.1 ≤ 2 * K[p] := by
    have hdist := Blocks.dinf_triangle x' x p.1
    have hs := Blocks.dinf_le_d1 x x'
    rw [Blocks.dinf_comm x x'] at hs
    omega
  have hMod (x x' : Fine) (γ : List Bnd) (hx : Blocks.dinf x p.1 < K[p])
      (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ K[p]) (hγ : IsShortest x x' γ) :
      ‖Ad (U.hol γ) (f x') - f x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S p) ^ β * (3 * t) := by
    have hLen : γ.length ≤ K[p] := hγ.2.2.trans_le hd
    by_cases hi : 1 ≤ i
    · have hPrefix (π : List Bnd) (hπ : π <+: γ) (Z : Mat) :
          ‖Ad (1 : Matˣ) (Ad (U.hol π) Z)‖ ≤ 2 * ‖Z‖ := by
        rw [Ad_one]
        have hLenπ := hπ.length_le.trans hLen
        obtain ⟨l, hl⟩ := hπ
        have hP : IsPath x π := (isPath_append.mp (hl.symm ▸ hγ.1)).1
        exact hTrans x π (Or.inl hx) hP hLenπ Z
      have hTel := telescope_le U f γ x 1 hγ.1 hPrefix
      rw [Ad_one, hγ.2.1] at hTel
      have hsum : (γ.map fun b => ‖bondDiff U f b‖).sum ≤ γ.length * (t / aB S p) := by
        have h := List.sum_le_length_nsmul (γ.map fun b => ‖bondDiff U f b‖) (t / aB S p)
            (fun w hw => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
          have hbDist := dinf_le_two_radius_of_start p hx hγ.1 hLen hb
          rw [bondDiff_eq_physicalSignedDiff, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (a0_pos S).le, le_div_iff₀ hK]
          simpa only [mul_assoc, mul_left_comm, mul_comm] using hDiff hi b.pos b.dir b.site hbDist)
        simpa only [List.length_map, nsmul_eq_mul] using h
      let r : ℝ := (Blocks.d1 x x' : ℝ) / aB S p
      have hr : 0 < r := div_pos (by exact_mod_cast d1_pos hne) hK
      have hr₁ : r ≤ 1 := (div_le_one hK).mpr (by dsimp only [aB]; exact_mod_cast hd)
      have hrβ : r ≤ r^β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr₁ hβ₁
      refine hTel.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans ?_)
      rw [hγ.2.2]
      change 2 * ((Blocks.d1 x x' : ℝ) * (t / aB S p)) ≤ r^β * (3 * t)
      calc
        _ = r * (2 * t) := by dsimp only [r]; ring
        _ ≤ r^β * (3 * t) := mul_le_mul hrβ (by linarith) (by positivity) (by positivity)
    · have hi₀ : i = 0 := by omega
      have hk₁ : K[p] = 1 := by change S.L ^ i = 1; rw [hi₀, pow_zero]
      have hd₁ : Blocks.d1 x x' = 1 := by
        rw [hk₁] at hd
        have hpos := d1_pos hne
        omega
      have hk₀ : aB S p = 1 := by change (S.L : ℝ)^i = 1; rw [hi₀, pow_zero]
      rw [hd₁, hk₀, Nat.cast_one, div_one, Real.one_rpow, one_mul]
      have htransport := hTrans x γ (Or.inl hx) hγ.1 hLen (f x')
      have hxval := hValue x (by omega)
      have hx'val := hValue x' (hNearPair x x' hx hd)
      exact (norm_sub_le _ _).trans (by linarith)
  have hbound := vector_cutoff_holder_le_of_local U p v φ (A := 2) (M := t) (D := 3 * t)
    (Φ₀ := ‖φ‖) (Φβ := H) (by norm_num) ht (by positivity) (norm_nonneg φ) hH hTrans
    (fun x hx => hφ x (not_lt_of_ge hx))
    (fun x => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm φ x)
    (walkCubeCutoffHolder_modulus i β φ)
    (fun _ x hx => hValue x (by omega)) (fun _ => hMod)
  have hHolder : holderNorm S.L i U β (fun (_ : Unit) => hmulL φ f) ≤ ‖φ‖ * (3 * t) + 2 * H * t :=
    (holderNorm_le_iff (by positivity)).mpr fun _ _ _ _ hne hd hγ =>
      (le_holderNorm (f := fun k x => (φ x : ℂ) • v k x) (0 : Fin 4) hne hd hγ).trans hbound
  exact hHolder.trans (by nlinarith only [mul_nonneg hH ht])

end

end CoreLean.WalkLocal
