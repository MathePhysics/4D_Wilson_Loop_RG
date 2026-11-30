/-
The invariance of the norms of `thm:small-field` under the gauge transformations of `T^{(0)}` (BALABAN_CORE.tex, the
last sentence of `thm:small-field`: "by the covariance (iii) they hold, with the same numbers, at the transforms of
`𝐔` by the gauge transformations of `T^{(0)}`"). For a gauge transformation `u` with unitary values: the
Hilbert–Schmidt norm is invariant under `Ad_{u(x)}` (`hs2_Ad_unitary`, `hs_Ad_unitary`, `nsq_Ad_unitary`); the Hölder
norm `eq:holder`, formed with the transports of the configuration, satisfies `‖Ad_uf‖^{U^u} = ‖f‖^U`
(`holderNorm_gauge_unitary`: along a shortest path `γ` from `x` to `x'`, `U^u(γ) = u(x)U(γ)u(x')⁻¹`); and `D^*_𝐔K` of
a family of `1`-forms is covariant (`DsUc_gauge`).
-/
import CoreLean.SFAssemblyLoc
import CoreLean.HolderNorm

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices LatticePaths RegularAverages SmallFieldDecay SFBox

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The Hilbert–Schmidt norm is invariant under `Ad_W` for a unitary `W`. -/
lemma hs2_Ad_unitary {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) (X : Mat) : hs2 (Ad W X) = hs2 X := by
  have hW' : (W : Mat)ᴴ * (W : Mat) = 1 := by
    have := mem_unitaryGroup_iff'.1 hW; rwa [star_eq_conjTranspose] at this
  have hW'' : (W : Mat) * (W : Mat)ᴴ = 1 := by
    have := mem_unitaryGroup_iff.1 hW; rwa [star_eq_conjTranspose] at this
  unfold hs2 Ad
  rw [inv_coe_unitary hW]
  have e : ((W : Mat) * X * (W : Mat)ᴴ)ᴴ * ((W : Mat) * X * (W : Mat)ᴴ) = (W : Mat) * (Xᴴ * X) * (W : Mat)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (W : Mat)ᴴ (W : Mat), hW', Matrix.one_mul]
  rw [e, ntr_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]

lemma hs_Ad_unitary {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) (X : Mat) : hs (Ad W X) = hs X := by
  unfold hs; rw [hs2_Ad_unitary hW]

lemma nsq_Ad_unitary {m : ℕ} {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) (v : Fin m → Mat) :
    nsq (fun k => Ad W (v k)) = nsq v := by
  simp only [nsq, hs2_Ad_unitary hW]

variable {n : ℕ} [NeZero n]

lemma AdF0_app (u : Site n → GLN) (l : Site n → Mat) (x : Site n) : AdF0 u l x = Ad (u x) (l x) := rfl

lemma AdF1_app (u : Site n → GLN) (A : Fin 4 → Site n → Mat) (μ : Fin 4) : AdF1 u A μ = AdF0 u (A μ) := rfl

lemma AdF0_sum {ι : Type*} (u : Site n → GLN) (s : Finset ι) (f : ι → Site n → Mat) :
    ∑ i ∈ s, AdF0 u (f i) = AdF0 u (∑ i ∈ s, f i) := by
  funext x; simp only [AdF0, Finset.sum_apply, Ad_sum]

lemma Ad_sum_rev {ι : Type*} (s : Finset ι) (W : GLN) (f : ι → Mat) : ∑ i ∈ s, Ad W (f i) = Ad W (∑ i ∈ s, f i) :=
  (Ad_sum s W f).symm

lemma smul_Ad' (W : GLN) (c : ℂ) (X : Mat) : c • Ad W X = Ad W (c • X) := (Ad_smul W c X).symm

lemma chain_of_isPath : ∀ (γ : List (Bond n)) (s : Site n), Transports.IsPath s γ → Chain s γ
  | [], _, _ => trivial
  | _ :: γ, _, ⟨hb, hγ⟩ => ⟨hb, chain_of_isPath γ _ hγ⟩

lemma endpt_eq_pend : ∀ (γ : List (Bond n)) (s : Site n), endpt s γ = Transports.pend s γ
  | [], _ => rfl
  | _ :: γ, _ => endpt_eq_pend γ _

/-- **The Hölder norm `eq:holder` is invariant under a unitary gauge transformation**:
`‖Ad_uf‖^{U^u} = ‖f‖^U`. -/
lemma holderNorm_gauge_unitary {ι : Type*} (L j : ℕ) (U : Config N n) (u : Site n → GLN)
    (hu : ∀ z, ((u z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) (β : ℝ) (f : ι → Site n → Mat) :
    Transports.holderNorm L j (U.gauge u) β (fun i x => Ad (u x) (f i x)) = Transports.holderNorm L j U β f := by
  have key : ∀ (i : ι) (x x' : Site n) (γ : List (Bond n)), Transports.IsShortest x x' γ →
      ‖Ad ((U.gauge u).hol γ) (Ad (u x') (f i x')) - Ad (u x) (f i x)‖ = ‖Ad (U.hol γ) (f i x') - f i x‖ := by
    intro i x x' γ hγ
    have he : endpt x γ = x' := by rw [endpt_eq_pend]; exact hγ.2.1
    have hh : (U.gauge u).hol γ = u x * U.hol γ * (u x')⁻¹ := by
      have := hol_gauge U u γ x (chain_of_isPath γ x hγ.1)
      rw [he] at this; exact this
    have e1 : Ad ((U.gauge u).hol γ) (Ad (u x') (f i x')) = Ad (u x) (Ad (U.hol γ) (f i x')) := by
      rw [hh]; exact Ad_gauge (u x) (U.hol γ) (u x') (f i x')
    rw [e1, ← Ad_sub]
    exact SupportCont.opNorm_Ad_unitary (hu x) _
  have hT : Transports.holderTerms L j (U.gauge u) β (fun i x => Ad (u x) (f i x)) =
      Transports.holderTerms L j U β f := by
    refine Set.ext fun t => ⟨?_, ?_⟩
    · rintro ⟨i, x, x', γ, hxx, hd, hγ, rfl⟩
      exact ⟨i, x, x', γ, hxx, hd, hγ, by rw [key i x x' γ hγ]⟩
    · rintro ⟨i, x, x', γ, hxx, hd, hγ, rfl⟩
      exact ⟨i, x, x', γ, hxx, hd, hγ, by rw [key i x x' γ hγ]⟩
  unfold Transports.holderNorm
  rw [hT]

/-- `D^*_UK = Σ_νD^*_{U,ν}K_ν` of a family of `1`-forms at a configuration `U`. -/
def DsUc (U : Config N n) (K : Fin 4 → Fin 4 → Site n → Mat) : Fin 4 → Site n → Mat :=
  fun μ x => ∑ ν, Dbw 1 U ν (K ν μ) x

lemma DsUc_cfgX (S : SeqDom) (X : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Mat) : DsUc (cfgX X) K = DsU S X K := rfl

/-- **The covariance of `J + D^*_𝐔K`**. -/
lemma DsUc_gauge (S : SeqDom) (X : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (u : Site (SequenceAverages.N0 S) → GLN) (J : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Mat) :
    AdF1 u J + DsUc ((cfgX X).gauge u) (fun i => AdF1 u (K i)) = AdF1 u (J + DsU S X K) := by
  funext μ x
  have h : ∀ ν, (fun i => AdF1 u (K i)) ν μ = AdF0 u (K ν μ) := fun ν => rfl
  simp only [Pi.add_apply, DsUc, DsU, h, Dbw_gauge, AdF1, AdF0, Ad_add, Ad_sum]

lemma DsUc_gauge0 (S : SeqDom) (X : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (u : Site (SequenceAverages.N0 S) → GLN) (J : Fin 4 → Site (SequenceAverages.N0 S) → Mat) :
    AdF1 u J + DsUc ((cfgX X).gauge u) 0 = AdF1 u (J + DsU S X 0) := by
  have h0 : (fun i => AdF1 u ((0 : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Mat) i)) = 0 := by
    funext i μ x; simp [AdF1, Ad]
  rw [← DsUc_gauge S X u J 0, h0]

lemma DsUc_gauge_zero (S : SeqDom) (X : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
    (u : Site (SequenceAverages.N0 S) → GLN) (K : Fin 4 → Fin 4 → Site (SequenceAverages.N0 S) → Mat) :
    0 + DsUc ((cfgX X).gauge u) (fun i => AdF1 u (K i)) = AdF1 u (0 + DsU S X K) := by
  have h0 : AdF1 u (0 : Fin 4 → Site (SequenceAverages.N0 S) → Mat) = 0 := by funext μ x; simp [AdF1, Ad]
  rw [← DsUc_gauge S X u 0 K, h0]

lemma Dfw_gauge' (a : ℂ) (U : Config N n) (u : Site n → GLN) (μ : Fin 4) (l : Site n → Mat) :
    Dfw a (U.gauge u) μ (fun x => Ad (u x) (l x)) = AdF0 u (Dfw a U μ l) := Dfw_gauge a U u μ l

lemma Dbw_gauge' (a : ℂ) (U : Config N n) (u : Site n → GLN) (μ : Fin 4) (l : Site n → Mat) :
    Dbw a (U.gauge u) μ (fun x => Ad (u x) (l x)) = AdF0 u (Dbw a U μ l) := Dbw_gauge a U u μ l

lemma Lap_gauge' (a : ℂ) (U : Config N n) (u : Site n → GLN) (l : Site n → Mat) :
    Lap a (U.gauge u) (fun x => Ad (u x) (l x)) = AdF0 u (Lap a U l) := Lap_gauge a U u l

lemma Ds1_gauge' (a : ℂ) (U : Config N n) (u : Site n → GLN) (A : Fin 4 → Site n → Mat) :
    Ds1 a (U.gauge u) (fun μ x => Ad (u x) (A μ x)) = AdF0 u (Ds1 a U A) := Ds1_gauge a U u A

/-! ### The pairings, the compressed kernels, and the compressions -/

lemma ntr_Ad_mul (W : GLN) (X Y : Mat) : ntr (Ad W X * Ad W Y) = ntr (X * Y) := by
  unfold Ad
  have e : ((W : Mat) * X * ((W⁻¹ : GLN) : Mat)) * ((W : Mat) * Y * ((W⁻¹ : GLN) : Mat)) =
      (W : Mat) * (X * Y) * ((W⁻¹ : GLN) : Mat) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((W⁻¹ : GLN) : Mat) (W : Mat), Units.inv_mul, Matrix.one_mul]
  rw [e, ntr_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- The pairings `Σ w tr(fg)` are invariant under a pointwise conjugation. -/
lemma wpair_Ad {ι : Type*} [Fintype ι] (w : ι → ℂ) (v : ι → GLN) (f g : ι → Mat) :
    ConcretePairing.wpair w (fun i => Ad (v i) (f i)) (fun i => Ad (v i) (g i)) = ConcretePairing.wpair w f g := by
  simp only [ConcretePairing.wpair_apply, ntr_Ad_mul]

lemma pairForm0_AdF0 (a : ℂ) (u : Site n → GLN) (f g : Site n → Mat) :
    SequenceOperators.pairForm0 a (AdF0 u f) (AdF0 u g) = SequenceOperators.pairForm0 a f g :=
  wpair_Ad _ u f g

lemma pairForm1_AdF1 (a : ℂ) (u : Site n → GLN) (A B : Fin 4 → Site n → Mat) :
    ConcretePairing.pairForm1 a (AdF1 u A) (AdF1 u B) = ConcretePairing.pairForm1 a A B := by
  simp only [ConcretePairing.pairForm1_apply']
  exact Finset.sum_congr rfl fun μ _ => wpair_Ad _ u (A μ) (B μ)

lemma pairB_Ad (S : SeqDom) (u : Site (SequenceAverages.N0 S) → GLN) (μ ν : SequenceIndex.BPt S → Mat) :
    SequenceIndex.pairB S N (fun y => Ad (SFCov.uB S u y) (μ y)) (fun y => Ad (SFCov.uB S u y) (ν y)) =
      SequenceIndex.pairB S N μ ν :=
  wpair_Ad _ _ μ ν

/-- **The compressed kernel of a conjugate**: if `A` is invertible with inverse `B` and commutes with `P`, and
`T'A = AT`, then `ckern P T' = A ckern P T B`, a unit with `ckern P T`. -/
lemma ckern_conj_isUnit {V : Type*} [AddCommGroup V] [Module ℂ V] {P T T' A B : Module.End ℂ V}
    (hAB : A * B = 1) (hBA : B * A = 1) (hPA : P * A = A * P) (hT : T' * A = A * T)
    (h : IsUnit (CompressedInverse.ckern P T)) : IsUnit (CompressedInverse.ckern P T') := by
  have hPB : P * B = B * P := by
    calc P * B = B * A * P * B := by rw [hBA, one_mul]
      _ = B * (P * A) * B := by rw [hPA]; simp only [mul_assoc]
      _ = B * P := by rw [mul_assoc, mul_assoc, hAB, mul_one]
  have hT' : T' = A * T * B := by
    calc T' = T' * A * B := by rw [mul_assoc, hAB, mul_one]
      _ = A * T * B := by rw [hT]
  have e : CompressedInverse.ckern P T' = A * CompressedInverse.ckern P T * B := by
    simp only [CompressedInverse.ckern]
    rw [hT', mul_add, add_mul, mul_sub, sub_mul, mul_one, hAB]
    have h1 : P * (A * T * B) * P = A * (P * T * P) * B := by
      calc P * (A * T * B) * P = (P * A) * T * (B * P) := by simp only [mul_assoc]
        _ = (A * P) * T * (P * B) := by rw [hPA, hPB]
        _ = A * (P * T * P) * B := by simp only [mul_assoc]
    have h2 : A * P * B = P := by rw [← hPA, mul_assoc, hAB, mul_one]
    rw [h1, h2]
  have hA : IsUnit A := ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  have hB : IsUnit B := ⟨⟨B, A, hBA, hAB⟩, rfl⟩
  rw [e]; exact (hA.mul h).mul hB

lemma piF0_AdL0 (S : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site (SequenceAverages.N0 S)))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified) :
    SequenceOperators.piF0 hG ΩD * SFCov.AdL0 S u = SFCov.AdL0 S u * SequenceOperators.piF0 hG ΩD := by
  refine LinearMap.ext fun l => ?_
  funext x
  simp only [Module.End.mul_apply, SFCov.AdL0_apply, SequenceOperators.piF0, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x ∈ ΩD
  · simp only [Set.indicator_of_mem hx, proj_Ad hG (huG x)]
  · simp only [Set.indicator_of_notMem hx]
    have : Ad (u x) (0 : Mat) = 0 := by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
    rw [this]

lemma piF1_AdL1 (S : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Site (SequenceAverages.N0 S)))
    (u : Site (SequenceAverages.N0 S) → GLN) (huG : ∀ x, u x ∈ G.complexified) :
    SequenceOperators.piF1 hG ΩD * SFCov.AdL1 S u = SFCov.AdL1 S u * SequenceOperators.piF1 hG ΩD := by
  refine LinearMap.ext fun (B : Form1 N (SequenceAverages.N0 S)) => ?_
  funext μ x
  simp only [Module.End.mul_apply, SFCov.AdL1_apply, AdF1, SequenceOperators.piF1, LinearMap.coe_mk,
    AddHom.coe_mk]
  by_cases hx : x ∈ SequenceOperators.bondsOf ΩD μ
  · simp only [Set.indicator_of_mem hx, proj_Ad hG (huG x)]
  · simp only [Set.indicator_of_notMem hx]
    have : Ad (u x) (0 : Mat) = 0 := by simpa using Ad_smul (u x) (0 : ℂ) (0 : Mat)
    rw [this]

/-- `Ad_u` with `u ∈ G` preserves `𝔤` in both directions. -/
lemma Ad_mem_lie_iff {G : GaugeGroup N} {W : GLN} (hW : W ∈ G.carrier) (Z : Mat) : Ad W Z ∈ G.lie ↔ Z ∈ G.lie := by
  refine ⟨fun h => ?_, fun h => G.Ad_mem_lie hW h⟩
  have := G.Ad_mem_lie (G.carrier.inv_mem hW) h
  rwa [← Ad_mul, inv_mul_cancel, Ad_one] at this

end SFBounds
end CoreLean

end
