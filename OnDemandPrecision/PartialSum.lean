import Std

namespace PartialSum

theorem star_first (a b c d : Int) :
    ((a+b)+(a+c)+(a+d)-(a+b+c+d))/2 = a := by
  omega

theorem star_image (T A B C : Int) :
    (∃ a b c d : Int, T=a+b+c+d ∧ A=a+b ∧ B=a+c ∧ C=a+d) ↔
      (A+B+C-T)%2=0 := by
  constructor
  · intro h
    rcases h with ⟨a,b,c,d,hT,hA,hB,hC⟩
    omega
  · intro h
    let a := (A+B+C-T)/2
    refine ⟨a,A-a,B-a,C-a, ?_, ?_, ?_, ?_⟩ <;> dsimp [a] <;> omega

theorem two_pairs_fiber (T A B a b c d : Int) :
    (T=a+b+c+d ∧ A=a+b ∧ B=a+c) ↔
      (b=A-a ∧ c=B-a ∧ d=T-A-B+a) := by
  constructor <;> intro h <;> rcases h with ⟨h1,h2,h3⟩ <;>
    exact ⟨by omega,by omega,by omega⟩

theorem tree_inverse (a b c d : Int) :
    ((a+b)-a=b) ∧ ((a+b+c+d)-(a+b)-c=d) := by
  omega

theorem tree_action (a b c d q0 q1 q2 q3 : Int) :
    q0*a+q1*b+q2*c+q3*d =
    q3*(a+b+c+d)+(q1-q3)*(a+b)+(q0-q1)*a+(q2-q3)*c := by
  simp only [Int.mul_add, Int.sub_mul]
  omega

theorem star_action_double (a b c d q0 q1 q2 q3 : Int) :
    2*(q0*a+q1*b+q2*c+q3*d) =
    2*q3*(a+b+c+d)+2*(q1-q3)*(a+b)+2*(q2-q3)*(a+c)+
      (q0-q1-q2+q3)*((a+b)+(a+c)+(a+d)-(a+b+c+d)) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  omega

theorem exchange (qi qj xi xj delta : Int) (h : qi ≤ qj) (hd : 0 ≤ delta) :
    qi*xi+qj*xj ≤ qi*(xi-delta)+qj*(xj+delta) := by
  have hh : 0 ≤ (qj-qi)*delta := Int.mul_nonneg (by omega) hd
  simp only [Int.mul_sub, Int.mul_add, Int.sub_mul] at hh ⊢
  omega

def voluntary : List (Int × Int) → Int → Int
  | [], z => z
  | p :: xs, z =>
      if p.1 ≤ p.2 + voluntary xs z then p.1 else p.2 + voluntary xs z

theorem voluntary_lower (xs : List (Int × Int)) (z b : Int)
    (h : ∀ p ∈ xs, b ≤ p.1 ∧ 0 ≤ p.2) (hz : b ≤ z) :
    b ≤ voluntary xs z := by
  induction xs with
  | nil => exact hz
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ ps, b ≤ q.1 ∧ 0 ≤ q.2 := by
      intro q hq
      exact h q (by simp [hq])
    have hi := ih ht
    simp only [voluntary]
    split <;> omega

theorem earliest (stop read terminal : Int) (xs : List (Int × Int))
    (hr : 0 ≤ read) (h : ∀ p ∈ xs, stop ≤ p.1 ∧ 0 ≤ p.2)
    (hz : stop ≤ terminal) :
    voluntary ((stop,read)::xs) terminal = stop := by
  have htail := voluntary_lower xs terminal stop h hz
  have hc : stop ≤ read + voluntary xs terminal := by omega
  simp [voluntary, hc]

end PartialSum

