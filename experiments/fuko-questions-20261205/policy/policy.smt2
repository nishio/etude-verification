; 2 つのポリシーの「許す操作」を、ワイルドカードを正規表現に直して比べる
; P1: "s3:Get*" を許す    P2: "s3:*" を許す
(declare-const action String)
(define-fun p1 ((a String)) Bool (str.in_re a (re.++ (str.to_re "s3:Get") re.all)))
(define-fun p2 ((a String)) Bool (str.in_re a (re.++ (str.to_re "s3:") re.all)))
; 問い 1: P1 は許すが P2 は許さない操作はあるか（P1 は P2 以下か）
(push) (assert (and (p1 action) (not (p2 action)))) (check-sat) (pop)
; 問い 2: P2 は許すが P1 は許さない操作はあるか（P2 は P1 より広いか）
(push) (assert (and (p2 action) (not (p1 action)))) (check-sat) (get-value (action)) (pop)
