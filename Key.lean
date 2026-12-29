import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Finite, real-valued core of the one-sample facility bound.
   Probabilities below are over orientations, not independent bits. -/
namespace Atlas
open Finset

theorem radius_charge {s D r B : ℝ}
    (hs : 0 ≤ s) (hb : D ≤ B) (hd : D ≤ 2*r) (hr : s*r ≤ B) :
    (s+1)*D ≤ 3*B := by
  nlinarith [mul_le_mul_of_nonneg_left hd hs]

theorem price_jump {b R gap prev newPrice oldPrice : ℝ}
    (hr : 0 ≤ R) (high : 8*R < b) (near : gap ≤ 2*R)
    (kept : b ≤ gap + prev)
    (best : newPrice ≤ 2*oldPrice → prev ≤ gap + b/4) :
    2*oldPrice < newPrice := by
  by_contra! h
  linarith [best h]

/-- Finite decision trees projected to one ring. Uncharged steps can
    branch arbitrarily. t is twice the preceding successful price. -/
inductive Run (f : ℝ) : ℝ → ℝ → Prop
| stop (t : ℝ) : Run f t 0
| skip {t u v p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (left : Run f t u) (right : Run f t v) :
    Run f t (p*u + (1-p)*v)
| bill {t c b u v p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (low : t ≤ c) (high : c ≤ f) (coin : b ≤ 4*p*c)
    (win : Run f (2*c) u) (lose : Run f t v) :
    Run f t (b + p*u + (1-p)*v)

theorem reserve {f t bill : ℝ} (h : Run f t bill) (ht : t ≤ 2*f) :
    bill ≤ 4*(2*f-t) := by
  induction h with
  | stop => linarith
  | @skip t u v p hp hq _ _ ih jh =>
    linarith [mul_le_mul_of_nonneg_left (ih ht) hp,
      mul_le_mul_of_nonneg_left (jh ht) (sub_nonneg.mpr hq)]
  | @bill t c b u v p hp hq low high coin _ _ ih jh =>
    linarith [mul_le_mul_of_nonneg_left (ih (by linarith)) hp,
      mul_le_mul_of_nonneg_left (jh ht) (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left low hp]

theorem ring_bound {f bill : ℝ} (hf : 0 ≤ f) (h : Run f 0 bill) :
    bill ≤ 8*f := by linarith [reserve h (by linarith)]

variable {Ω I : Type} [Fintype Ω] [Fintype I]

/-- a double-labelled coordinates; I indexes single-labelled ones.
    s counts the labels on the sample side. -/
structure Split (Ω I : Type) [Fintype Ω] [Fintype I] where
  w : Ω → ℝ
  wpos : ∀ x, 0 ≤ w x
  norm : ∑ x, w x = 1
  flip : I → Equiv.Perm Ω
  h : I → Ω → ℝ
  bit : ∀ i x, h i x = 0 ∨ h i x = 1
  a : ℝ
  apos : 0 ≤ a
  s : Ω → ℝ
  hits : ∀ x, s x = a + ∑ i, h i x
  m : ℝ
  size : ∀ x, m = 2*a + ∑ i, (h i x + (1-h i x))
  L : ℝ
  lp : 0 ≤ L
  odds : ∀ i x, w x ≤ L * w (flip i x)
  switchSide : ∀ i x, h i x = 0 → h i (flip i x) = 1 ∧ s (flip i x) = s x + 1

namespace Split
variable (P : Split Ω I)
theorem hn (i : I) (x : Ω) : 0 ≤ P.h i x := by
  rcases P.bit i x with e|e <;> linarith

theorem sn (x : Ω) : 0 ≤ P.s x := by
  rw [P.hits]
  exact add_nonneg P.apos (sum_nonneg fun i _ => P.hn i x)

theorem single (i : I) :
    ∑ x, P.w x / (P.s x + 1) * (1 - P.h i x) ≤
    ∑ x, P.L * P.w x / P.s x * P.h i x := by
  rw [← Equiv.sum_comp (P.flip i) (fun x => P.L * P.w x / P.s x * P.h i x)]
  apply sum_le_sum
  intro x _
  rcases P.bit i x with e|e
  · obtain ⟨d,g⟩ := P.switchSide i x e
    simp only [e,d,g,sub_zero,mul_one]
    exact div_le_div_of_nonneg_right (P.odds i x) (by linarith [P.sn x])
  · simp only [e,sub_self,mul_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg P.lp (P.wpos _)) (P.sn _)) (P.hn _ _)

theorem miss :
    ∑ x, P.w x / (P.s x + 1) * (∑ i, (1-P.h i x)) ≤ P.L := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => P.single i) ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ x, P.L * P.w x := by
      apply sum_le_sum
      intro x _
      rw [← mul_sum]
      have h0 := mul_nonneg P.lp (P.wpos x)
      have aux : ∑ i, P.h i x ≤ P.s x := by linarith [P.hits x, P.apos]
      refine le_trans (mul_le_mul_of_nonneg_left aux (div_nonneg h0 (P.sn x))) ?_
      by_cases e : P.s x = 0
      · simpa [e] using h0
      · exact le_of_eq (div_mul_cancel₀ _ e)
    _ = _ := by rw [← mul_sum, P.norm,mul_one]

theorem reciprocal :
    ∑ x, P.w x / (P.s x + 1) * P.m ≤ 2 + P.L := by
  calc
    _ ≤ ∑ x, (2 * P.w x + P.w x / (P.s x + 1) * (∑ i, (1-P.h i x))) := by
      apply sum_le_sum
      intro x _
      have h : P.m ≤ 2*(P.s x + 1) + ∑ i, (1-P.h i x) := by
        have e := P.size x
        rw [sum_add_distrib] at e
        have q : 0 ≤ ∑ i, P.h i x := sum_nonneg fun i _ => P.hn i x
        linarith [P.hits x]
      have s0 : 0 < P.s x + 1 := by linarith [P.sn x]
      linarith [mul_le_mul_of_nonneg_left h (div_nonneg (P.wpos x) s0.le),
        div_mul_cancel₀ (P.w x) s0.ne']
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, P.norm, mul_one]; exact add_le_add le_rfl P.miss

theorem core {D : Ω → ℝ} {B : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ P.m)
    (cap : ∀ x, (P.s x+1)*D x ≤ 3*B) :
    ∑ x, P.w x * (P.m * D x) ≤ (2 + P.L) * (3*B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right P.reciprocal (by linarith : (0:ℝ) ≤ 3*B))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  have s0 : 0 < P.s x + 1 := by linarith [P.sn x]
  have u := mul_le_mul_of_nonneg_left (cap x)
    (mul_nonneg (div_nonneg (P.wpos x) s0.le) hm)
  have v := congrArg (fun z => z * (P.m * D x)) (div_mul_cancel₀ (P.w x) s0.ne')
  linarith
end Split

/-- A covering grid, including its innermost ball. -/
theorem grid (k : ℕ) {u r A : ℝ} (ha : 1 ≤ A) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (top : r ≤ u*A^k) :
    ∃ j : ℕ, j ≤ k ∧ r ≤ u*A^j ∧ u*A^j ≤ u + A*r := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, top, ?_⟩
    rw [pow_zero,mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) hr)
  | succ k ih =>
    by_cases e : r ≤ u*A^k
    · obtain ⟨j,l,a,b⟩ := ih e
      exact ⟨j, Nat.le.step l,a,b⟩
    · refine ⟨k+1,le_rfl,top,?_⟩
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge e) (by linarith : 0 ≤ A)]

/-- Inequality for each payment to the greedy sample facilities. -/
theorem sample_pay {rx dx rz dz : ℝ} (zx : 0 ≤ dz) (xx : 0 ≤ dx)
    (sep : rz < rx → 2*rx ≤ dx + dz + 2*rz) :
    rx-dx ≤ rz + dz/2 := by
  by_cases e : rz < rx
  · linarith [sep e]
  · linarith

namespace Split
variable (P : Split Ω I)
theorem truncation {D : Ω → ℝ} {B N : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ P.m)
    (cap : ∀ x, (P.s x+1)*D x ≤ 3*B) (solo : ∀ x, D x ≤ B)
    (threshold : min P.m (2+P.L) ≤ N) :
    ∑ x, P.w x * (P.m * D x) ≤ N * (3*B) := by
  rcases min_le_iff.mp threshold with small | big
  · calc
      _ ≤ ∑ x, P.w x * (N * (3*B)) := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (P.wpos x)
        linarith [mul_le_mul_of_nonneg_left (solo x) hm,
          mul_le_mul_of_nonneg_right small hb, mul_nonneg hm hb]
      _ = _ := by rw [← sum_mul, P.norm, one_mul]
  · exact le_trans (P.core hb hm cap) (mul_le_mul_of_nonneg_right big (by linarith))

/-- Conditional bills on a fixed orientation: each high component
    is generated by the decision tree, low includes the tail. -/
theorem cluster {k : ℕ} {f T N : ℝ} {D low online : Ω → ℝ}
    {high : Ω → Fin (k+1) → ℝ} (hf : 0 ≤ f) (ht : 0 ≤ T)
    (hn : 0 < N)
    (hm : 0 ≤ P.m) (threshold : min P.m (2+P.L) ≤ N)
    (cap : ∀ x, (P.s x+1)*D x ≤ 3*(f+T)) (solo : ∀ x, D x ≤ f+T)
    (trees : ∀ x j, Run f 0 (high x j))
    (lowCost : ∀ x, low x ≤ 8*(P.m*D x)/N + 8*k*T)
    (charge : ∀ x, online x ≤ 2*(low x + ∑ j, high x j)) :
    ∑ x, P.w x * online x ≤ (16*k + 64)*(f+T) := by
  have q := P.truncation (add_nonneg hf ht) hm cap solo threshold
  have base : ∀ x, ∑ j, high x j ≤ (k+1:ℝ)*(8*f) := by
    intro x
    calc
      _ ≤ ∑ _j : Fin (k+1), 8*f := sum_le_sum fun j _ => ring_bound hf (trees x j)
      _ = _ := by simp
  calc
    _ ≤ ∑ x, (P.w x * (16*(k+1:ℝ)*(f+T)) + P.w x * (P.m * D x) * (16/N)) := by
      apply sum_le_sum
      intro x _
      have h : online x ≤ 16*(k+1:ℝ)*(f+T) + P.m*D x*(16/N) := by
        have e : 16*(P.m*D x)/N = P.m*D x*(16/N) := by ring
        have g : 2*(8*(P.m*D x)/N) = 16*(P.m*D x)/N := by ring
        linarith [base x,lowCost x,charge x]
      linarith [mul_le_mul_of_nonneg_left h (P.wpos x)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, P.norm, one_mul, ← sum_mul]
      have q' := (div_le_iff₀ hn).mpr (show
        (∑ x, P.w x * (P.m * D x)) * 16 ≤ (48*(f+T))*N by linarith)
      rw [← mul_div_assoc]
      linarith

end Split

/-- Combining conditional cluster estimates, including preprocessing.
    G indexes unordered-pair configurations, C indexes padded clusters. -/
theorem combine {G C : Type} [Fintype G] [Fintype C]
    (p : G → ℝ) (b a : G → C → ℝ) (initial : G → ℝ)
    {k opt : ℝ} (hk : 0 ≤ k) (hp : ∀ g, 0 ≤ p g)
    (init : ∀ g, initial g ≤ 2*∑ c, b g c)
    (clusters : ∀ g c, a g c ≤ (16*k + 64)*b g c)
    (unionBound : ∑ g, p g * (∑ c, b g c) ≤ 2*opt) :
    ∑ g, p g * (initial g + ∑ c, a g c) ≤ (32*k + 132)*opt := by
  calc
    _ ≤ ∑ g, p g * (∑ c, b g c) * (16*k + 66) := by
      apply sum_le_sum
      intro g _
      have h : ∑ c, a g c ≤ (16*k+64) * ∑ c, b g c := by
        rw [mul_sum]
        exact sum_le_sum fun c _ => clusters g c
      have v : initial g + ∑ c, a g c ≤ (∑ c, b g c) * (16*k+66) := by
        linarith [init g]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left v (hp g)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith [mul_le_mul_of_nonneg_right unionBound (by linarith : 0 ≤ 16*k+66)]

end Atlas

namespace Atlas
open Finset

theorem online_step {p b c paid : ℝ}
    (hp : 0 ≤ p) (bound : paid ≤ 2*c)
    (floorCoin : b ≤ 4*p*c) (ceilCoin : 2*p*c ≤ b) :
    b + p*paid ≤ 2*b ∧ b ≤ 4*p*c :=
  ⟨by linarith [mul_le_mul_of_nonneg_left bound hp], floorCoin⟩

/-- Matrix of expected hits by old purchases; rows are purchase
    times, columns are the future phases. -/
theorem path_bound {J H : Type} [Fintype J] [Fintype H]
    (hits : J → H → ℝ) (openings : J → ℝ) (cost : H → ℝ)
    (phases : ∀ i, 1 ≤ cost i + ∑ j, hits j i)
    (old : ∀ j, ∑ i, hits j i ≤ openings j)
    {total : ℝ} (allcost : ∑ i, cost i ≤ total)
    (allopen : ∑ j, openings j ≤ total) :
    (Fintype.card H : ℝ) ≤ 2*total := by
  have e : ∑ _i : H, (1:ℝ) ≤ ∑ i, (cost i + ∑ j, hits j i) :=
    sum_le_sum fun i _ => phases i
  rw [sum_add_distrib, sum_comm] at e
  have h : ∑ j, ∑ i, hits j i ≤ ∑ j, openings j := sum_le_sum fun j _ => old j
  have u : ∑ _i : H, (1:ℝ) = (Fintype.card H : ℝ) := by simp
  linarith

theorem noisy_ratio {opt clean h cost p : ℝ}
    (hn : 0 ≤ h) (hard : h ≤ 2*clean) (keep : 1/2 ≤ p)
    (mix : p*clean ≤ cost) (offline : opt ≤ 4) : h*opt ≤ 16*cost := by
  have hc : 0 ≤ clean := by linarith
  linarith [mul_le_mul_of_nonneg_left offline hn,
    mul_le_mul_of_nonneg_right keep hc]

end Atlas

#print axioms Atlas.radius_charge
#print axioms Atlas.price_jump
#print axioms Atlas.reserve
#print axioms Atlas.ring_bound
#print axioms Atlas.Split.hn
#print axioms Atlas.Split.sn
#print axioms Atlas.Split.single
#print axioms Atlas.Split.miss
#print axioms Atlas.Split.reciprocal
#print axioms Atlas.Split.core
#print axioms Atlas.grid
#print axioms Atlas.sample_pay
#print axioms Atlas.Split.truncation
#print axioms Atlas.Split.cluster
#print axioms Atlas.combine
#print axioms Atlas.online_step
#print axioms Atlas.path_bound
#print axioms Atlas.noisy_ratio

namespace Atlas
open Finset

/-- Data and local obligations for one fixed union cluster.
    The sample radius is arbitrary when the sample is empty. -/
structure Ledger (k : ℕ) (n L : ℝ) where
  Ω : Type
  [finiteΩ : Fintype Ω]
  I : Type
  [finiteI : Fintype I]
  split : Split Ω I
  size_lo : 0 ≤ split.m
  size_hi : split.m ≤ 2*n
  odds_hi : split.L ≤ L
  f : ℝ
  T : ℝ
  fee : 0 ≤ f
  radial : 0 ≤ T
  D : Ω → ℝ
  r : Ω → ℝ
  solo : ∀ x, D x ≤ f
  separated : ∀ x, D x ≤ 2*r x
  sampled : ∀ x, split.s x * r x ≤ f+T
  low : Ω → ℝ
  online : Ω → ℝ
  high : Ω → Fin (k+1) → ℝ
  tree : ∀ x j, Run f 0 (high x j)
  low_bound : ∀ x, low x ≤ 8*(split.m*D x)/(k:ℝ)^k + 8*k*T
  history : ∀ x, online x ≤ 2*(low x + ∑ j, high x j)

attribute [instance] Ledger.finiteΩ Ledger.finiteI

namespace Ledger
variable {k : ℕ} {n L : ℝ}
noncomputable def cost (A : Ledger k n L) : ℝ :=
  ∑ x, A.split.w x * A.online x

theorem certified (A : Ledger k n L) (hk : 2 ≤ (k:ℝ))
    (choice : min (2*n) (2+L) ≤ (k:ℝ)^k) :
    A.cost ≤ (16*k+64)*(A.f+A.T) := by
  have t : min A.split.m (2+A.split.L) ≤ (k:ℝ)^k :=
    le_trans (min_le_min A.size_hi (add_le_add le_rfl A.odds_hi)) choice
  have b : ∀ x, A.D x ≤ A.f+A.T := fun x =>
    le_trans (A.solo x) (le_add_of_nonneg_right A.radial)
  exact A.split.cluster A.fee A.radial (pow_pos (by linarith : (0:ℝ)< k) k)
    A.size_lo t (fun x => radius_charge (A.split.sn x) (b x)
      (A.separated x) (A.sampled x)) b A.tree A.low_bound A.history

/-- The full constant for any family of finite split ledgers. The
    construction of these ledgers from a metric and a field is on paper. -/
theorem sample_bound {G C : Type} [Fintype G] [Fintype C]
    (p : G → ℝ) (A : G → C → Ledger k n L) (initial : G → ℝ)
    {opt : ℝ} (hk : 2 ≤ (k:ℝ)) (choice : min (2*n) (2+L) ≤ (k:ℝ)^k)
    (hp : ∀ g, 0 ≤ p g)
    (setup : ∀ g, initial g ≤ 2*∑ c, ((A g c).f+(A g c).T))
    (unionCost : ∑ g, p g * (∑ c, ((A g c).f+(A g c).T)) ≤ 2*opt) :
    ∑ g, p g * (initial g + ∑ c, (A g c).cost) ≤ (32*k+132)*opt :=
  combine p (fun g c => (A g c).f+(A g c).T) (fun g c => (A g c).cost)
    initial (by linarith : (0:ℝ) ≤ k) hp setup
    (fun g c => (A g c).certified hk choice) unionCost

end Ledger
end Atlas

#print axioms Atlas.Ledger.certified
#print axioms Atlas.Ledger.sample_bound
