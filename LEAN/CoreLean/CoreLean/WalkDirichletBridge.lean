module

public import CoreLean.WalkBridge
public import CoreLean.WalksG
public import CoreLean.WalkGSeries
public import CoreLean.SmallFieldOperator

@[expose] public section

/-! The walk partition on a concrete Dirichlet domain of the fine torus. -/

namespace CoreLean
namespace WalkBridge

open Lattices PartitionUnity Set

variable (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

local notation "Fine" => Site (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "s₀" => (toScales S hM hR).s 0

/-- The torus or a union of cells of the scale-zero walk grid. -/
def GridDirichlet (ΩD : Set (Tor (ellT S.L S.mT))) : Prop :=
  ΩD = univ ∨ ∀ y ∈ ΩD, ∃ g : Fin 4 → ℤ,
    let c := qT (ellT S.L S.mT) (fun i => (g i : ℝ) * s₀)
    dist y c ≤ s₀ / 2 ∧ ∀ z, dist z c ≤ s₀ / 2 → z ∈ ΩD

/-- Pull back the concrete Dirichlet domain along the torus quotient. -/
def toDomainsDirichlet {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) : Domains (toScales S hM hR) :=
  { toDomains S hM hR with
    ΩD := qT (ellT S.L S.mT) ⁻¹' ΩD
    hD := by
      rcases hD with hD | hD
      · exact Or.inl (by simp [hD])
      · right
        intro x hx
        obtain ⟨g, hxg, hg⟩ := hD (qT (ellT S.L S.mT) x) hx
        let p (i : Fin 4) := (g i : ℝ) * s₀
        refine ⟨p, fun i => ⟨g i, mul_comm _ _⟩, ?_, ?_⟩
        · change dT (toScales S hM hR).hℓ x p ≤ s₀ / 2
          rw [dT_eq, ← dist_eq_norm]
          exact hxg
        · intro z hz
          change dT (toScales S hM hR).hℓ z p ≤ s₀ / 2 at hz
          rw [dT_eq, ← dist_eq_norm] at hz
          exact hg _ hz }

/-- The partition function of a walk cube on the fine Dirichlet lattice. -/
noncomputable def hWDir {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (q : (toScales S hM hR).Idx) (x : Fine) : ℝ :=
  (toDomainsDirichlet S hM hR hD).hpu q (lift S x)

/-- Every retained Dirichlet walk cube is a walk cube of the same sequence
on the torus. -/
theorem inD_of_inDdir {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) {q : (toScales S hM hR).Idx}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : (toDomains S hM hR).InD q := by
  obtain ⟨e, hcell, hnext, _⟩ := hq
  exact ⟨e, hcell, hnext, fun _ => Set.subset_univ _⟩

/-- The Dirichlet walk cutoff is supported in the same radius as the
torus cutoff. -/
theorem hWDir_support {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (q : (toScales S hM hR).Idx) {x : Fine}
    (hx : 2 / 3 * (toScales S hM hR).s q.1 ≤
      dT (toScales S hM hR).hℓ (lift S x) (cen ((toScales S hM hR).s q.1) q.2)) :
    hWDir S hM hR hD q x = 0 := (toDomainsDirichlet S hM hR hD).pu_support q hx

/-- The first-difference bound for the concrete Dirichlet walk cutoff. -/
theorem hWDir_lip {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|)
    (q : (toScales S hM hR).Idx) (x y : Fine) :
    |hWDir S hM hR hD q x - hWDir S hM hR hD q y| ≤
      (776 * max C 3 * S.L + 3) / (toScales S hM hR).s q.1 *
        ((Blocks.dinf x y : ℝ) * eta S.L S.k) := by
  have h := (toDomainsDirichlet S hM hR hD).pu_lip hC0 hC q (lift S x) (lift S y)
  rwa [dT_lift] at h

/-- The squares of the walk partition sum to one at the retained fine sites. -/
theorem hWDir_sum {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) {x : Fine} (hx : S.ef x ∈ ΩD) :
    ∑ q, hWDir S hM hR hD q x ^ 2 = 1 := by
  unfold hWDir
  apply (toDomainsDirichlet S hM hR hD).pu_sum
  change qT (ellT S.L S.mT) (lift S x) ∈ ΩD
  rwa [qT_lift]

/-- The Dirichlet walk partition acts as the identity on a supported
fine-lattice function. -/
theorem hWDir_apply_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (f : Fine → V) (hf : ∀ x, S.ef x ∉ ΩD → f x = 0) (x : Fine) :
    (∑ q, (hWDir S hM hR hD q x : ℂ) ^ 2 • f x) = f x := by
  classical
  by_cases hx : S.ef x ∈ ΩD
  · rw [← Finset.sum_smul]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, hWDir_sum S hM hR hD hx,
      Complex.ofReal_one, one_smul]
  · simp [hf x hx]

open SmallFieldDecay in
/-- Multiplication by a partition function on the concrete scalar lattice. -/
noncomputable def hCDir {N : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (q : (toScales S hM hR).Idx) :
    Module.End ℂ (Fine → Matrix (Fin N) (Fin N) ℂ) where
  toFun f x := (hWDir S hM hR hD q x : ℂ) • f x
  map_add' f g := by funext x; exact smul_add _ (f x) (g x)
  map_smul' c f := by funext x; exact smul_comm _ c (f x)

open SmallFieldDecay in
/-- The Dirichlet partition of unity as a compressed scalar operator identity. -/
theorem hCDir_partition {N : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) :
    ∑ q, piD (N := N) (S.ef ⁻¹' ΩD) * hCDir S hM hR hD q * hCDir S hM hR hD q =
      piD (N := N) (S.ef ⁻¹' ΩD) := by
  classical
  refine LinearMap.ext fun f => ?_
  funext x
  simp only [LinearMap.sum_apply, Finset.sum_apply, mul_apply_eq_comp, piD_apply]
  by_cases hx : S.ef x ∈ ΩD
  · have he : x ∈ S.ef ⁻¹' ΩD := hx
    simp only [ite_eq_left he, hCDir, LinearMap.coe_mk, AddHom.coe_mk, smul_smul,
      ← pow_two, ← Finset.sum_smul, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      hWDir_sum S hM hR hD hx, Complex.ofReal_one, one_smul]
  · have he : x ∉ S.ef ⁻¹' ΩD := hx
    simp only [ite_eq_right he, Finset.sum_const_zero]

end WalkBridge

namespace WalksG

section

variable {D : Type*} [Fintype D]

/-- The scalar first-remainder identity on a compressed Dirichlet space.
The partition and the agreement with each local operator are needed on
the range of the compression. -/
theorem first_remainder_compressed {R : Type*} [Ring R] (P Δ : R) (h G : D → R)
    (hlocal : ∀ q, P * h q * Δ * G q * h q = P * h q * h q)
    (hpart : ∑ q, P * h q * h q = P) :
    P * Δ * G0 h G = P - P * Rp Δ h G := by
  calc
    _ = ∑ q, (P * h q * h q - P * (Kp Δ (h q) * G q * h q)) := by
      simp only [G0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← hlocal q]
      unfold Kp
      noncomm_ring
    _ = (∑ q, P * h q * h q) - P * Rp Δ h G := by
      rw [Rp, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = _ := by rw [hpart]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The scalar Neumann series on a Dirichlet compression from the first
approximation and a strict remainder bound. -/
theorem scalar_cinv_series_compressed (P Δ : Module.End ℂ V) (h G : D → Module.End ℂ V)
    (hP : P * P = P) (hPG : P * G0 h G = G0 h G) (hGP : G0 h G * P = G0 h G)
    (hlocal : ∀ q, P * h q * Δ * G q * h q = P * h q * h q)
    (hpart : ∑ q, P * h q * h q = P)
    (hR : ‖LinearMap.toContinuousLinearMap (Rp Δ h G * P)‖ < 1) :
    IsUnit (CompressedInverse.ckern P Δ) ∧
      CompressedInverse.cinv P Δ =
        G0 h G * ((∑' n : ℕ, LinearMap.toContinuousLinearMap (Rp Δ h G * P) ^ n : V →L[ℂ] V) :
          Module.End ℂ V) :=
  WalkGSeries.cinv_series P Δ (G0 h G) (Rp Δ h G) hP hPG hGP
    (first_remainder_compressed P Δ h G hlocal hpart) hR

end

end WalksG

namespace WalkBridge

open SmallFieldDecay CompressedInverse Lattices Set

variable (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {N : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Matrix (Fin N) (Fin N) ℂ
set_option quotPrecheck false in
local notation "Cube" => (toScales S hM hR).Idx

/-- The scalar first remainder for the concrete Dirichlet partition and
compressed local inverses, given local agreement on the retained support. -/
theorem scalar_first_remainder_dirichlet {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) (Δ : Module.End ℂ Form)
    (Dloc : Cube → Set Fine) (Tloc : Cube → Module.End ℂ Form)
    (hcover : ∀ q x, S.ef x ∈ ΩD → hWDir S hM hR hD q x ≠ 0 → x ∈ Dloc q)
    (hunit : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (Dloc q)) (Tloc q)))
    (hagrees : ∀ q,
      piD (S.ef ⁻¹' ΩD) * hCDir S hM hR hD q * Δ * cinv (piD (Dloc q)) (Tloc q) *
        hCDir S hM hR hD q =
      piD (S.ef ⁻¹' ΩD) * hCDir S hM hR hD q * Tloc q * cinv (piD (Dloc q)) (Tloc q) *
        hCDir S hM hR hD q) :
    let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
    let H : Cube → Module.End ℂ Form := hCDir S hM hR hD
    let G : Cube → Module.End ℂ Form := fun q => cinv (piD (Dloc q)) (Tloc q)
    P * Δ * WalksG.G0 H G = P - P * WalksG.Rp Δ H G := by
  classical
  dsimp only
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  let H : Cube → Module.End ℂ Form := hCDir S hM hR hD
  let G : Cube → Module.End ℂ Form := fun q => cinv (piD (Dloc q)) (Tloc q)
  change P * Δ * WalksG.G0 H G = P - P * WalksG.Rp Δ H G
  refine WalksG.first_remainder_compressed P Δ H G ?_ (hCDir_partition S hM hR hD)
  intro q
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  · have hqP : P * H q * piD (Dloc q) = P * H q := by
      refine LinearMap.ext fun f => ?_
      funext x
      by_cases hx : x ∈ S.ef ⁻¹' ΩD
      · by_cases hh : hWDir S hM hR hD q x = 0
        · simp [P, H, hCDir, piD_apply, hx, hh, mul_apply_eq_comp]
        · simp [P, H, hCDir, piD_apply, hx, hcover q x hx hh, mul_apply_eq_comp]
      · simp [P, piD_apply, hx, mul_apply_eq_comp]
    have hInv : piD (Dloc q) * Tloc q * G q = piD (Dloc q) :=
      LinearMap.ext (P_T_cinv (piD_idem _) (hunit q hq))
    have hag : P * H q * Δ * G q * H q = P * H q * Tloc q * G q * H q := hagrees q
    rw [hag]
    calc
      _ = P * H q * (piD (Dloc q) * Tloc q * G q) * H q := by
        simpa only [mul_assoc] using
          (congrArg (fun Z : Module.End ℂ Form => Z * Tloc q * G q * H q) hqP).symm
      _ = _ := by rw [hInv, hqP]
  · have hzero : H q = 0 := by
      refine LinearMap.ext fun f => ?_
      funext x
      simp [H, hCDir, hWDir, PartitionUnity.Domains.hpu, hq]
    rw [hzero]
    simp

end WalkBridge

end CoreLean
