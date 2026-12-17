open util/integer

enum color { Red, Green, Yellow }

sig SIGNAL {
	var timer : one Int,
	var status : one color
}

pred transition [ x : SIGNAL ] {
	(int x.timer = int 0 and x.status = Red and int x.timer' = int 2 and x.status' = Green) or
	(int x.timer = int 0 and x.status = Yellow and int x.timer' = int 2 and x.status' = Red) or
	(int x.timer = int 0 and x.status = Green and int x.timer' =  int 2 and x.status' = Yellow) or
	(int x.timer > int 0 and int x.timer' = int x.timer.sub[1] and x.status = x.status')
}

fact {
	all signal : SIGNAL | int signal.timer = int 2 and signal.status = Red
	always {
		all signal : SIGNAL | transition[signal ]
	}
}

run  test { some signal : SIGNAL | eventually signal.status = Green } for exactly 1 SIGNAL, 20 steps

assert REQ_001 { 
	always {
		all signal : SIGNAL | signal.status = Yellow implies (signal.status = Yellow until signal.status = Red)
	}
}

check REQ_001  for exactly 1 SIGNAL, 40 steps

