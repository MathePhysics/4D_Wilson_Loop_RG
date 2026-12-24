/-
The transposed factor (BALABAN_CORE.tex, the proof of `thm:walks`, the step "the transposed factor": "`G_□` is
symmetric, `P` and `P_□` are symmetric, and `K(h)^T = -K(h)` …; hence
`V_□^T = h_□G_□(-K(h_□) + h_□DPD^* - DP_□D^*h_□)`"), in abstract form for a bilinear form `B` (the pairing
`eq:pairing`):

* `IsAdj B T T'`: `B(Tf, g) = B(f, T'g)`; `IsAdj.mul` (in the reversed order), `IsAdj.add`, `IsAdj.sub`, `IsAdj.neg`,
  `IsAdj.sum`;
* `Wfac_adj`: from the symmetry of `A_s`, `DPD^*`, `DP_□D^*`, `h_□`, `G_□`, the transpose of `V_□ = W_□G_□h_□` is
  `h_□G_□(-K(h_□) + h_□DPD^* - DP_□D^*h_□)`, with `K(h) = hA_s - A_sh`;
* `RG_adj`: the transpose of `R_G = Σ_□V_□` is `Σ_□V_□^T`.
-/
module

public import CoreLean.WalkIdentities

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace WalkIdentities

section Adj

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (B : LinearMap.BilinForm ℂ V)

/-- `T'` is the transpose of `T` with respect to `B`. -/
def IsAdj (T T' : Module.End ℂ V) : Prop := ∀ f g, B (T f) g = B f (T' g)

variable {B}

lemma IsAdj.mul {T₁ T₁' T₂ T₂' : Module.End ℂ V} (h₁ : IsAdj B T₁ T₁') (h₂ : IsAdj B T₂ T₂') :
    IsAdj B (T₁ * T₂) (T₂' * T₁') := fun f g => by
  show B (T₁ (T₂ f)) g = B f (T₂' (T₁' g))
  rw [h₁, h₂]

lemma IsAdj.add {T₁ T₁' T₂ T₂' : Module.End ℂ V} (h₁ : IsAdj B T₁ T₁') (h₂ : IsAdj B T₂ T₂') :
    IsAdj B (T₁ + T₂) (T₁' + T₂') := fun f g => by
  simp only [LinearMap.add_apply, map_add, LinearMap.add_apply, h₁ f g, h₂ f g]

lemma IsAdj.neg {T T' : Module.End ℂ V} (h : IsAdj B T T') : IsAdj B (-T) (-T') := fun f g => by
  simp only [LinearMap.neg_apply, map_neg, LinearMap.neg_apply, h f g]

lemma IsAdj.sub {T₁ T₁' T₂ T₂' : Module.End ℂ V} (h₁ : IsAdj B T₁ T₁') (h₂ : IsAdj B T₂ T₂') :
    IsAdj B (T₁ - T₂) (T₁' - T₂') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add h₂.neg

lemma IsAdj.sum {D : Type*} (s : Finset D) {T T' : D → Module.End ℂ V} (h : ∀ q, IsAdj B (T q) (T' q)) :
    IsAdj B (∑ q ∈ s, T q) (∑ q ∈ s, T' q) := fun f g => by
  simp only [LinearMap.sum_apply, map_sum, h _ f g]

/-- **The transposed factor** `V_□^T = h_□G_□(-K(h_□) + h_□DPD^* - DP_□D^*h_□)`. -/
theorem Wfac_adj {A Pp Pq h G : Module.End ℂ V} (hA : IsAdj B A A) (hPp : IsAdj B Pp Pp) (hPq : IsAdj B Pq Pq)
    (hh : IsAdj B h h) (hG : IsAdj B G G) :
    IsAdj B (Wfac A Pp Pq h * G * h) (h * G * (-(h * A - A * h) + h * Pp - Pq * h)) := by
  have hW : IsAdj B (Wfac A Pp Pq h) ((A * h - h * A) + h * (Pp - Pq) + (h * Pq - Pq * h)) :=
    ((hh.mul hA).sub (hA.mul hh)).add ((hPp.sub hPq).mul hh) |>.add ((hPq.mul hh).sub (hh.mul hPq))
  have e : (A * h - h * A) + h * (Pp - Pq) + (h * Pq - Pq * h) = -(h * A - A * h) + h * Pp - Pq * h := by
    noncomm_ring
  rw [e] at hW
  have := (hW.mul hG).mul hh
  rwa [← mul_assoc h G] at this

/-- **`R_G^T = Σ_□V_□^T`.** -/
theorem RG_adj {D : Type*} [Fintype D] {A Pp : Module.End ℂ V} {Pq h G : D → Module.End ℂ V} (hA : IsAdj B A A)
    (hPp : IsAdj B Pp Pp) (hPq : ∀ q, IsAdj B (Pq q) (Pq q)) (hh : ∀ q, IsAdj B (h q) (h q))
    (hG : ∀ q, IsAdj B (G q) (G q)) :
    IsAdj B (RG A Pp Pq h G) (∑ q, h q * G q * (-(h q * A - A * h q) + h q * Pp - Pq q * h q)) :=
  IsAdj.sum _ fun q => Wfac_adj hA hPp (hPq q) (hh q) (hG q)

end Adj

end WalkIdentities
end CoreLean

end
