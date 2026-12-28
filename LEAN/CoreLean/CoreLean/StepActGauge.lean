/-
`thm:fluctuation-integral`(ii) of BALABAN_CORE.tex, "Invariance under the gauge transformations with values in `G`": the
activity at `q^u` for the integrand `Φ` is the activity at `q` for the integrand `Φ(Ad_u·)`.

* `adMat u R`: the matrix of `Ad_u` on the coordinates of the functions on `R`; it is orthogonal (`adMat_orth`);
* `cvec_adMat`, `mop_gauge`: the coordinates and the matrices of covariant operators;
* `ActStep.opΓ_gauge`, `ActStep.opT_gauge`: covariance of the operators with parameters which vanish off `Z`;
* `ActStep.fI_gauge`: the substitution in the integral.
-/
module

public import CoreLean.RemRowsGauge
public import CoreLean.LADomGauge
public import CoreLean.GaussOrth
public import CoreLean.StepActLin

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid GridMaps BlockFormDirichlet

variable {N : ℕ} [NeZero N]

section Coord

variable {G : GaugeGroup N} (hG : G.LieInput) {T : SeqDom}

/-- `Ad_u` on the functions on the bonds of the layers. -/
def adB (u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    LBond T → Matrix (Fin N) (Fin N) ℂ := fun c => Ad (u (LayerBump.initialFine T c)) (f c)

/-- **The matrix of `Ad_u`** on the coordinates of the functions on `R`. -/
def adMat (u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (R : Set (LBond T)) :
    Matrix (Cix hG R) (Cix hG R) ℝ := fun i i' =>
  if i.1 = i'.1 then (ntr (eb hG i.2 * Ad (u (LayerBump.initialFine T i.1.1)) (eb hG i'.2))).re else 0

variable {u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)

include hu

lemma ntr_ad_real (g : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hg : g ∈ G.carrier) (a a' : Fin (Module.finrank ℝ (HS hG))) :
    (((ntr (eb hG a * Ad g (eb hG a'))).re : ℝ) : ℂ) = ntr (eb hG a * Ad g (eb hG a')) := by
  have h2 : (Ad g (eb hG a'))ᴴ = Ad g (eb hG a') := (GaugeGroup.mem_lie_iff.1 (GaugeGroup.Ad_mem_lie hg (eb_lie hG a'))).2
  refine Complex.conj_eq_iff_re.1 ?_
  rw [← ntr_conjTranspose, Matrix.conjTranspose_mul, eb_herm, h2, ntr_mul_comm]

/-- `Σ_a (O_u z)(c, a)e_a = Ad_{u(c)}Σ_a z(c, a)e_a`. -/
theorem cvec_adMat (R : Set (LBond T)) (z : Cix hG R → ℂ) :
    cvec hG R (cR (adMat hG u R) *ᵥ z) = adB u (cvec hG R z) := by
  funext c
  by_cases hc : c ∈ R
  · have hl : Ad (u (LayerBump.initialFine T c)) (cvec hG R z c) ∈ G.lieC :=
      GaugeGroup.Ad_mem_lieC_of_mem (hu _) (cvec_lieC hG z c)
    show _ = Ad (u (LayerBump.initialFine T c)) (cvec hG R z c)
    rw [← sum_eb_lieC hG hl, cvec_of_mem hG _ ⟨c, hc⟩]
    refine Finset.sum_congr rfl fun a _ => congrArg (· • eb hG a) ?_
    rw [cvec_of_mem hG _ ⟨c, hc⟩]
    show ∑ i : Cix hG R, _ * z i = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨c, hc⟩ : {c // c ∈ R})]
    · have e : ∀ s : Fin (Module.finrank ℝ (HS hG)) → ℂ, ntr (eb hG a * Ad (u (LayerBump.initialFine T c)) (∑ a', s a' • eb hG a')) =
          ∑ a', ntr (eb hG a * Ad (u (LayerBump.initialFine T c)) (eb hG a')) * s a' := fun s => by
        rw [Ad_sum, Finset.mul_sum, ← ntrL_apply, map_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [ntrL_apply, Ad_smul, mul_smul_comm, ntr_smul, mul_comm]
      rw [e]
      refine Finset.sum_congr rfl fun a' _ => ?_
      congr 1
      show (((adMat hG u R (⟨c, hc⟩, a) (⟨c, hc⟩, a')) : ℝ) : ℂ) = _
      unfold adMat
      rw [ite_eq_left rfl]
      exact ntr_ad_real hG hu _ (hu _) a a'
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun a' _ => ?_
      show (((adMat hG u R (⟨c, hc⟩, a) (c', a')) : ℝ) : ℂ) * _ = 0
      unfold adMat
      rw [ite_eq_right fun h => hc' h.symm, Complex.ofReal_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · show _ = Ad (u (LayerBump.initialFine T c)) (cvec hG R z c)
    rw [cvec_of_notMem hG _ hc, cvec_of_notMem hG _ hc]; simp [Ad]

omit hu in
/-- The transpose is the matrix of `Ad_{u⁻¹}`. -/
lemma adMat_transpose (R : Set (LBond T)) : (adMat hG u R)ᵀ = adMat hG (fun x => (u x)⁻¹) R := by
  ext ⟨c, a⟩ ⟨c', a'⟩
  by_cases h : c = c'
  · subst h
    refine (ite_eq_left rfl).trans (Eq.trans (congrArg Complex.re ?_) (ite_eq_left rfl).symm)
    show ntr (eb hG a' * Ad _ (eb hG a)) = ntr (eb hG a * Ad (u _)⁻¹ (eb hG a'))
    rw [ntr_mul_comm, ntr_Ad_mul]
  · exact (ite_eq_right fun h' => h h'.symm).trans (ite_eq_right h).symm

/-- `O_{u⁻¹}O_u = 1`. -/
lemma adMat_inv_mulVec (R : Set (LBond T)) (z : Cix hG R → ℂ) :
    cR (adMat hG (fun x => (u x)⁻¹) R) *ᵥ (cR (adMat hG u R) *ᵥ z) = z := by
  have h2 := congrArg (cco hG R) (cvec_adMat hG (u := fun x => (u x)⁻¹) (fun x => G.carrier.inv_mem (hu x)) R
    (cR (adMat hG u R) *ᵥ z))
  rw [cco_cvec, cvec_adMat hG hu] at h2
  have h3 : adB (fun x => (u x)⁻¹) (adB u (cvec hG R z)) = cvec hG R z := funext fun c => by
    show Ad (u _)⁻¹ (Ad (u _) _) = _
    rw [← Ad_mul, inv_mul_cancel, Ad_one]
  rw [h2, h3, cco_cvec]

/-- **The matrix of `Ad_u` is orthogonal** for `u` with values in `G`. -/
theorem adMat_orth (R : Set (LBond T)) : IsOrth (adMat hG u R) := by
  have e : cR (adMat hG (fun x => (u x)⁻¹) R) * cR (adMat hG u R) = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, adMat_inv_mulVec hG hu, Matrix.one_mulVec]
  have e2 : (adMat hG (fun x => (u x)⁻¹) R * adMat hG u R).map (Complex.ofRealHom : ℝ →+* ℂ) =
      (1 : Matrix (Cix hG R) (Cix hG R) ℝ).map (Complex.ofRealHom : ℝ →+* ℂ) := by
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact e
  have key : (adMat hG u R)ᵀ * adMat hG u R = 1 := by
    rw [adMat_transpose]
    exact Matrix.map_injective Complex.ofReal_injective e2
  exact ⟨key, mul_eq_one_comm.1 key⟩

/-- **The matrices of an operator and its gauge transform.** -/
theorem mop_gauge (R' R : Set (LBond T)) {K K' : (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)}
    (hK : PresLie G K) (h : ∀ f, K' (adB u f) = adB u (K f)) :
    mop hG R' R K' * cR (adMat hG u R) = cR (adMat hG u R') * mop hG R' R K := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mop_mulVec, mop_mulVec, cvec_adMat hG hu, h]
  obtain ⟨z, hz⟩ : ∃ z, z = cvec hG R (Pi.single i 1) := ⟨_, rfl⟩
  rw [← hz]
  have h1 : ∀ c, K z c ∈ G.lieC := hK z fun c => by rw [hz]; exact cvec_lieC hG _ c
  have h2 := congrArg (cco hG R') (cvec_adMat hG hu R' (cco hG R' (K z)))
  rw [cco_cvec, cvec_cco hG fun c _ => h1 c] at h2
  rw [h2]
  funext j
  have h3 : restrBonds R' (K z) j.1.1 = K z j.1.1 := by rw [restr_apply, ite_eq_left j.1.2]
  show ntr (eb hG j.2 * Ad _ (K z j.1.1)) = ntr (eb hG j.2 * Ad _ (restrBonds R' (K z) j.1.1))
  rw [h3]

omit hu in
/-- `Ad_u` on the functions on the bonds of the layers, as an equivalence. -/
def adBE (u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (LBond T → Matrix (Fin N) (Fin N) ℂ) ≃L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := adB u
      invFun := adB fun x => (u x)⁻¹
      map_add' := fun f g => funext fun c => Ad_add _ _ _
      map_smul' := fun t f => funext fun c => Ad_smul _ _ _
      left_inv := fun f => funext fun c => by
        show Ad (u _)⁻¹ (Ad (u _) _) = _
        rw [← Ad_mul, inv_mul_cancel, Ad_one]
      right_inv := fun f => funext fun c => by
        show Ad (u _) (Ad (u _)⁻¹ _) = _
        rw [← Ad_mul, mul_inv_cancel, Ad_one] }

omit hu in
/-- **A series of covariant operators is covariant.** -/
theorem tsum_gauge {I : Type*} (t : I → ℂ)
    (K K' : I → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ ι, t ι ≠ 0 → ∀ f, K' ι (adB u f) = adB u (K ι f)) (f : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    (∑' ι, t ι • K' ι) (adB u f) = adB u ((∑' ι, t ι • K ι) f) := by
  have e : ∀ ι, t ι • K' ι = (adBE u).arrowCongr (adBE u) (t ι • K ι) := fun ι => by
    by_cases h0 : t ι = 0
    · rw [h0]
      refine ContinuousLinearMap.ext fun g => funext fun c => ?_
      show (0 : ℂ) • K' ι g c = Ad (u _) ((0 : ℂ) • K ι ((adBE u).symm g) c)
      rw [zero_smul, zero_smul]; simp [Ad]
    · refine ContinuousLinearMap.ext fun g => ?_
      have h1 := h ι h0 ((adBE u).symm g)
      rw [show adB u ((adBE u).symm g) = g from (adBE u).apply_symm_apply g] at h1
      show t ι • K' ι g = adBE u (t ι • K ι ((adBE u).symm g))
      rw [h1, map_smul]; rfl
  rw [tsum_congr e, ← ContinuousLinearEquiv.map_tsum]
  show adBE u ((∑' ι, t ι • K ι) ((adBE u).symm (adBE u f))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]; rfl

end Coord

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Z : Finset (scaleGrid S (n + 1)).Idx} {q : Quad (TT) N}
  (hq : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm Z) q)
  (hle : G.carrier ≤ G.complexified)
  {u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
  {Z₀ : Finset (scaleGrid S n).Idx} (hZ : coarseSet S hj Z₀ ⊆ Z) {s : (scaleGrid S (n + 1)).Idx → ℂ}
  (hs : ∀ C, C ∉ Z → s C = 0)

include hq hle hu hZ hs

/-- **Covariance of `Γ(s)`** under the gauge transformations with values in `G`. -/
theorem opΓ_gauge {Sb : Set (Bd S n)} (hSb : Sb ⊆ bStarO S n) (f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ) :
    A.opΓ Sb Z₀ s (q.gauge u) (adB u f) = adB u (A.opΓ Sb Z₀ s q f) := by
  obtain ⟨b, hb⟩ := A.famΓ hSb
  refine tsum_gauge (T := TT) _ (fun ι => A.KΓ Sb ι q) (fun ι => A.KΓ Sb ι (q.gauge u)) (fun ι h0 g => ?_) f
  have h1 := hq.mono (A.cf_sub Z₀ hZ hs _ h0)
  exact hb.covariant ι q u (fun x => hle (hu x)) h1 (admissible_QGamXT_gauge hG hle hu h1) g

/-- **Covariance of `T(s)`** under the gauge transformations with values in `G`. -/
theorem opT_gauge {Sb : Set (Bd S n)} (hSb : Sb ⊆ bStarO S n) (f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ) :
    A.opT Sb Z₀ s (q.gauge u) (adB u f) = adB u (A.opT Sb Z₀ s q f) := by
  obtain ⟨b, hb⟩ := A.famT hSb
  refine tsum_gauge (T := TT) _ (fun ι => A.KT Sb ι q) (fun ι => A.KT Sb ι (q.gauge u)) (fun ι h0 g => ?_) f
  have h1 := hq.mono (A.cf_sub Z₀ hZ hs _ h0)
  exact hb.covariant ι q u (fun x => hle (hu x)) h1 (admissible_QGamXT_gauge hG hle hu h1) g

omit hq hle hZ hs in
/-- The field with the coordinates `O_ux` is `Ad_u` of the field. -/
theorem fld_gauge {Sb : Set (Bd S n)} (x : Cix hG (A.u₀ Sb Z₀) → ℝ) :
    A.fld Sb Z₀ (adMat hG u (A.u₀ Sb Z₀) *ᵥ x) =
      RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) (A.fld Sb Z₀ x) := by
  funext μ y
  show ∑ c : LBond (TT), _ = Ad _ (∑ c : LBond (TT), _)
  rw [Ad_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [cV_cR, cvec_adMat hG hu]
  by_cases h : key S n (μ, y) = c.1
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 : LayerBump.initialFine (TT) c = SFCov.ups (hS S) S.mT S.k n y := by
      rw [← ups_crd_row S n mw hmw hC (Nat.lt_of_succ_le hj) c (congrArg (fun p => p.1) h).symm,
        ← show levelPoint S n y = c.1.2.1 from congrArg (fun p => p.2.1) h]
      exact congrArg _ (RetainedInteriorStraddling.levelCoordinates S (Nat.lt_of_succ_le hj).le y)
    show Ad (u _) _ = Ad (u _) _
    rw [h1]
  · rw [ite_eq_right h, ite_eq_right h]; simp [Ad]

/-- **The substitution `A ↦ Ad_uA` in the integral of an activity.** -/
theorem fI_gauge {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℂ 𝔸] {Sb : Set (Bd S n)} (hSb : Sb ⊆ bStarO S n)
    (Φ : Fd N S n → 𝔸) :
    A.fI Sb Z₀ s (q.gauge u) 0 Φ =
      A.fI Sb Z₀ s q 0 fun B => Φ (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) := by
  have hS0 : S₀ S n Sb Z₀ ⊆ bStarO S n := fun b hb => hSb hb.1
  have h1 := symM_orth (adMat_orth hG hu _) (mop_gauge hG hu (A.u₀ Sb Z₀) (A.u₀ Sb Z₀)
    (presLie_tsum hG _ fun ι => presLie_smul hG (A.lieΓ hS0 ι q) _) (A.opΓ_gauge hq hle hu hZ hs hS0))
  have h2 := mop_gauge hG hu (A.u₀ Sb Z₀) (A.u₁ Sb Z₀) 
    (presLie_tsum hG _ fun ι => presLie_smul hG (A.lieΓ hSb ι q) _) (A.opΓ_gauge hq hle hu hZ hs hSb)
  have h3 := mop_gauge hG hu (A.u₁ Sb Z₀) (A.uS Sb) 
    (presLie_tsum hG _ fun ι => presLie_smul hG (A.lieT hSb ι q) _) (A.opT_gauge hq hle hu hZ hs hSb)
  have h4 : A.Bs Sb Z₀ s (q.gauge u) * cR (adMat hG u (A.uS Sb)) = cR (adMat hG u (A.u₀ Sb Z₀)) * A.Bs Sb Z₀ s q := by
    unfold Bs
    exact (Matrix.mul_assoc _ _ _).trans ((congrArg (_ * ·) h3).trans ((Matrix.mul_assoc _ _ _).symm.trans
      ((congrArg (· * _) h2).trans (Matrix.mul_assoc _ _ _))))
  have h := (adMat_orth hG hu (A.u₀ Sb Z₀)).condI_gam h1 (adMat_orth hG hu (A.uS Sb)) h4 0 fun x => Φ (A.fld Sb Z₀ x)
  rw [Matrix.mulVec_zero] at h
  refine h.trans ?_
  unfold fI
  simp only [A.fld_gauge hu]
  rfl

omit hZ hs

variable {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr Pr' : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr']
  {𝓛 : Set Pr} {𝓛' : Set Pr'} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] {Gm Gm' : Type*} {κ E₀ εV t : ℝ}

/-- **The activity at `q^u`** is the activity at `q` for the integrands `A ↦ Φ(Ad_uA)`. -/
theorem actH_gauge (hSb : Sb ⊆ bStarO S n)
    (d₁ : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (d₂ : FluctData G S n Λ Sb 𝓛' 𝔸 Gm' κ E₀ εV t)
    {𝔊₁ : Finset Gm} {𝔊₂ : Finset Gm'} (hY : d₁.Y0 𝔊₁ = d₂.Y0 𝔊₂) {l₁ : Pr} {l₂ : Pr'}
    (hd : ∀ p ∈ d₁.pairs hj 𝔊₁ Z, ∀ B : Fd N S n, (∀ μ y, B μ y ∈ G.lie) →
      d₁.actTerm 𝔊₁ l₁ p.1 (d₁.cutF 𝔊₁ p.1 p.2) (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) =
        d₂.actTerm 𝔊₂ l₂ p.1 (d₂.cutF 𝔊₂ p.1 p.2) B) :
    A.actH d₁ 𝔊₁ Z (q.gauge u) l₁ = A.actH d₂ 𝔊₂ Z q l₂ := by
  have hZ0 : d₁.Z0 𝔊₁ = d₂.Z0 𝔊₂ := by unfold FluctData.Z0; rw [hY]
  have hp : d₂.pairs hj 𝔊₂ Z = d₁.pairs hj 𝔊₁ Z := by unfold FluctData.pairs; rw [hY, hZ0]
  unfold ActStep.actH ActStep.actHc FluctData.actSum
  rw [hp, hZ0]
  refine Finset.sum_congr rfl fun p hpm => ?_
  have hZ : coarseSet S hj (d₂.Z0 𝔊₂ p.1 p.2) ⊆ Z := by
    rw [← hZ0]; exact (Finset.mem_filter.1 hpm).2.2.2.2.1
  have e : A.fPair d₁ 𝔊₁ Z (d₁.cutF 𝔊₁) (fun _ _ _ => 0) (q.gauge u) l₁ p.1 p.2 =
      A.fPair d₂ 𝔊₂ Z (d₂.cutF 𝔊₂) (fun _ _ _ => 0) q l₂ p.1 p.2 := funext fun s => by
    rw [fPair_eq, fPair_eq, hZ0]
    exact (A.fI_gauge hq hle hu hZ (A.ext0_zero s) hSb _).trans (A.fI_congr _ _ _ (hd p hpm))
  rw [e]

end ActStep

end WalkFamilies
end CoreLean
